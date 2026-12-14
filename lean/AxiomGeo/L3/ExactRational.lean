import AxiomGeo.L2.LinearInverse
import AxiomGeo.L2.Quantities

set_option autoImplicit false

namespace AxiomGeo.ExactRational

/-- Executable exact-rational checked division. Zero denominators are rejected
rather than using the totalized field division convention. -/
def solveLinear (a b : ℚ) : Option ℚ := if a = 0 then none else some (b/a)

theorem solve_linear_zero (b : ℚ) : solveLinear 0 b = none := by simp [solveLinear]

theorem solve_linear_valid (a b : ℚ) (ha : a ≠ 0) :
    solveLinear a b = some (b/a) := by simp [solveLinear, ha]

theorem solve_linear_correct (a b x : ℚ) (h : solveLinear a b = some x) : a*x = b := by
  by_cases ha : a = 0
  · simp [solveLinear, ha] at h
  · have hx : b/a = x := by simpa [solveLinear, ha] using h
    rw [← hx]
    field_simp [ha] <;> ring

theorem solve_linear_complete (a b x : ℚ) (ha : a ≠ 0) (h : a*x = b) :
    solveLinear a b = some x := by
  rw [solve_linear_valid a b ha]
  congr 1
  apply (div_eq_iff ha).2
  nlinarith only [h]

/-- Real correspondence for the exact-rational solve, independent of a native
floating-point conversion. -/
theorem solve_linear_real_correspondence (a b x : ℚ) (h : solveLinear a b = some x) :
    (a:ℝ)*(x:ℝ) = (b:ℝ) := by
  exact_mod_cast (solve_linear_correct a b x h)

/-- Exact rational affine readout and correction. Negative gains are allowed;
zero gain is not invertible. -/
def predict (gain offset x : ℚ) : ℚ := gain*x+offset

def correct (gain offset y : ℚ) : Option ℚ := solveLinear gain (y-offset)

theorem correct_predict (gain offset x : ℚ) (h : gain ≠ 0) :
    correct gain offset (predict gain offset x) = some x := by
  unfold correct predict
  apply solve_linear_complete _ _ _ h
  ring

theorem correction_sound (gain offset y x : ℚ) (h : correct gain offset y = some x) :
    predict gain offset x = y := by
  have he := solve_linear_correct gain (y-offset) x h
  unfold predict
  nlinarith only [he]

theorem correction_error_bound (gain offset x e recovered : ℚ) (hg : 0 < gain)
    (h : correct gain offset (predict gain offset x+e) = some recovered) :
    |recovered-x| = |e|/gain := by
  have he := correction_sound gain offset (predict gain offset x+e) recovered h
  unfold predict at he
  have hr : recovered-x = e/gain := by
    apply (eq_div_iff (ne_of_gt hg)).2
    nlinarith only [he]
  rw [hr, abs_div, abs_of_pos hg]

/-- An executable sufficient-statistics kernel for one parameter. The inputs
are exact, already-scaled coefficients and observations. -/
structure Reading where
  coefficient : ℚ
  weight : ℚ
  observation : ℚ
  deriving Repr

def accumulate : List Reading → ℚ × ℚ
  | [] => (0,0)
  | r :: rs =>
    let t := accumulate rs
    (r.weight*r.coefficient^2+t.1, r.weight*r.coefficient*r.observation+t.2)

def validWeights : List Reading → Bool
  | [] => true
  | r :: rs => decide (0 ≤ r.weight) && validWeights rs

def ridge (rows : List Reading) (penalty prior : ℚ) : Option ℚ :=
  let t := accumulate rows
  let c := t.1+penalty
  if validWeights rows = true ∧ 0 ≤ penalty ∧ 0 < c then
    solveLinear c (t.2+penalty*prior)
  else none

def rowLoss (rows : List Reading) (x : ℚ) : ℚ :=
  match rows with
  | [] => 0
  | r :: rs => r.weight*(r.coefficient*x-r.observation)^2+rowLoss rs x

def ridgeLoss (rows : List Reading) (p m x : ℚ) : ℚ := rowLoss rows x+p*(x-m)^2

theorem accumulate_append (xs ys : List Reading) :
    accumulate (xs++ys) = ((accumulate xs).1+(accumulate ys).1,
      (accumulate xs).2+(accumulate ys).2) := by
  induction xs with
  | nil => simp [accumulate]
  | cons r rs ih =>
    simp only [List.cons_append, accumulate, ih, Prod.mk.injEq]
    constructor <;> ring

theorem valid_weights_iff (rows : List Reading) :
    validWeights rows = true ↔ ∀ r ∈ rows, 0 ≤ r.weight := by
  induction rows with
  | nil => simp [validWeights]
  | cons r rs ih =>
    simp only [validWeights, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨hr, hrs⟩ s (h|h)
      · rw [h]; exact hr
      · exact hrs s h
    · intro h
      exact ⟨h r (Or.inl rfl), fun s hs => h s (Or.inr hs)⟩

theorem accumulate_nonnegative (rows : List Reading) (h : ∀ r ∈ rows, 0 ≤ r.weight) :
    0 ≤ (accumulate rows).1 := by
  induction rows with
  | nil => simp [accumulate]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hs := ih (fun s hs => h s (by simp [hs]))
    exact add_nonneg (mul_nonneg hr (sq_nonneg _)) hs

theorem ridge_reject_zero_curvature (rows : List Reading) (p m : ℚ)
    (h : (accumulate rows).1+p = 0) : ridge rows p m = none := by
  simp [ridge, h]

theorem ridge_normal (rows : List Reading) (p m x : ℚ) (h : ridge rows p m = some x) :
    0 < (accumulate rows).1+p ∧
      ((accumulate rows).1+p)*x = (accumulate rows).2+p*m := by
  by_cases hc : validWeights rows = true ∧ 0 ≤ p ∧ 0 < (accumulate rows).1+p
  · have hs : solveLinear ((accumulate rows).1+p) ((accumulate rows).2+p*m) = some x := by
      simpa [ridge, hc] using h
    exact ⟨hc.2.2, solve_linear_correct _ _ _ hs⟩
  · simp [ridge, hc] at h

theorem ridge_complete (rows : List Reading) (p m : ℚ)
    (hw : ∀ r ∈ rows, 0 ≤ r.weight) (hp : 0 ≤ p) (hc : 0 < (accumulate rows).1+p) :
    ridge rows p m = some (((accumulate rows).2+p*m)/((accumulate rows).1+p)) := by
  have hv := (valid_weights_iff rows).2 hw
  have hn := ne_of_gt hc
  simp [ridge, hv, hp, hc, solveLinear, hn]

theorem row_loss_expansion (rows : List Reading) (x z : ℚ) :
    rowLoss rows x = rowLoss rows z +
      2*((accumulate rows).1*z-(accumulate rows).2)*(x-z) +
      (accumulate rows).1*(x-z)^2 := by
  induction rows with
  | nil => simp [rowLoss, accumulate]
  | cons r rs ih =>
    simp only [rowLoss, accumulate]
    rw [ih]
    ring

theorem ridge_gap (rows : List Reading) (p m x z : ℚ) (h : ridge rows p m = some z) :
    ridgeLoss rows p m x = ridgeLoss rows p m z + ((accumulate rows).1+p)*(x-z)^2 := by
  have hn := (ridge_normal rows p m z h).2
  unfold ridgeLoss
  rw [row_loss_expansion rows x z]
  have he : (accumulate rows).1*z-(accumulate rows).2 = p*m-p*z := by
    nlinarith only [hn]
  rw [he]
  ring

theorem ridge_minimum (rows : List Reading) (p m x z : ℚ) (h : ridge rows p m = some z) :
    ridgeLoss rows p m z ≤ ridgeLoss rows p m x := by
  rw [ridge_gap rows p m x z h]
  have hp := mul_nonneg (ridge_normal rows p m z h).1.le (sq_nonneg (x-z))
  linarith only [hp]

theorem ridge_unique (rows : List Reading) (p m x z : ℚ) (h : ridge rows p m = some z)
    (he : ridgeLoss rows p m x = ridgeLoss rows p m z) : x = z := by
  rw [ridge_gap rows p m x z h] at he
  have hzero : ((accumulate rows).1+p)*(x-z)^2 = 0 := by nlinarith only [he]
  have hs := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (ridge_normal rows p m z h).1)
  rw [pow_two] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)

/-- Regression examples evaluated by Lean itself, with exact arithmetic. -/
theorem exact_calibration_fixture : correct (5/2) (-1) 9 = some 4 := by
  unfold correct
  apply solve_linear_complete
  · norm_num
  · norm_num

theorem exact_ridge_fixture : ridge [⟨1,1,2⟩,⟨2,1,5⟩] 1 0 = some 2 := by
  first
  | decide +kernel
  | norm_num [ridge, validWeights, accumulate, solveLinear]

theorem invalid_ridge_fixture : ridge [⟨1,-1,2⟩] 2 0 = none := by decide

end AxiomGeo.ExactRational

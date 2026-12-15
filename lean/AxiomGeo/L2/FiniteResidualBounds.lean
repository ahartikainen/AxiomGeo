import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteResidualBounds
open LinearIdentifiability
variable {I : Type} [Fintype I]

def dot (x y : I → ℝ) : ℝ := FiniteOperators.inner x y
def normSq (x : I → ℝ) : ℝ := dot x x

theorem normSq_nonnegative (x : I → ℝ) : 0 ≤ normSq x := FiniteOperators.inner_self_nonnegative x

theorem normSq_zero_iff (x : I → ℝ) : normSq x=0 ↔ x=fun _ => 0 := by
  constructor
  · exact FiniteOperators.inner_self_zero x
  · intro h; rw [h]; simp [normSq,dot,FiniteOperators.inner]

/-- Finite real Cauchy-Schwarz, by a nonnegative squared residual, including
zero-dimensional spaces and zero vectors. -/
theorem cauchy_schwarz_squared (x y : I → ℝ) : (dot x y)^2 ≤ normSq x*normSq y := by
  let a := normSq x
  let b := normSq y
  let c := dot x y
  have hb := normSq_nonnegative y
  by_cases hz : b=0
  · have hy : y=fun _ => 0 := (normSq_zero_iff y).1 hz
    rw [hy]; simp [dot,normSq,FiniteOperators.inner]
  · have hpos : 0<b := lt_of_le_of_ne hb (Ne.symm hz)
    have he : normSq (fun i => b*x i-c*y i)=b^2*a-2*b*c*c+c^2*b := by
      change (∑ i, (b*x i-c*y i)*(b*x i-c*y i)) = _
      change _ = b^2*(∑ i, x i*x i)-2*b*c*(∑ i, x i*y i)+c^2*(∑ i, y i*y i)
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hn := normSq_nonnegative (fun i => b*x i-c*y i)
    rw [he] at hn
    have hprod : 0 ≤ b*(a*b-c^2) := by nlinarith only [hn]
    have hh : 0 ≤ a*b-c^2 := by
      by_contra! hneg
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hpos hneg)
    change c^2 ≤ a*b
    linarith only [hh]

/-- Lower quadratic-form bound, required explicitly of the actual matrix.
This is an a posteriori bound for a candidate solution, not a spectral
condition-number algorithm or existence claim. -/
def Coercive (A : I → I → ℝ) (alpha : ℝ) : Prop :=
  ∀ x, alpha*normSq x ≤ dot x (forward A x)

def residual (A : I → I → ℝ) (b x : I → ℝ) : I → ℝ := fun i => forward A x i-b i

theorem residual_error_action (A : I → I → ℝ) (b x sol : I → ℝ) (h : forward A sol=b) :
    residual A b x=forward A (fun i => x i-sol i) := by
  rw [forward_sub,h]; rfl

theorem coercive_injective (A : I → I → ℝ) (alpha : ℝ) (ha : 0<alpha) (h : Coercive A alpha) :
    Function.Injective (forward A) := by
  apply injective_of_trivial_kernel
  intro x hx
  have hc := h x
  rw [hx] at hc
  have hzero : dot x (fun _ => 0)=0 := by simp [dot,FiniteOperators.inner]
  rw [hzero] at hc
  have hn := normSq_nonnegative x
  have hz : normSq x=0 := by
    by_contra he
    exact (not_lt_of_ge hc) (mul_pos ha (lt_of_le_of_ne hn (Ne.symm he)))
  exact (normSq_zero_iff x).1 hz

theorem residual_bound (A : I → I → ℝ) (alpha : ℝ) (b x sol : I → ℝ)
    (ha : 0<alpha) (h : Coercive A alpha) (hs : forward A sol=b) :
    alpha^2*normSq (fun i => x i-sol i) ≤ normSq (residual A b x) := by
  let e : I → ℝ := fun i => x i-sol i
  let r := residual A b x
  have hr : r=forward A e := residual_error_action A b x sol hs
  have hc : alpha*normSq e ≤ dot e r := by rw [hr]; exact h e
  have hn := normSq_nonnegative e
  have hnn := normSq_nonnegative r
  change alpha^2*normSq e ≤ normSq r
  by_cases he : normSq e=0
  · rw [he,mul_zero]; exact hnn
  · have hep : 0<normSq e := lt_of_le_of_ne hn (Ne.symm he)
    have hnon : 0≤alpha*normSq e := mul_nonneg ha.le hn
    have hd : 0≤dot e r := hnon.trans hc
    have hsq : (alpha*normSq e)^2 ≤ (dot e r)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hd hnon)]
    have hcs := cauchy_schwarz_squared e r
    have hp : (alpha^2*normSq e)*normSq e ≤ normSq r*normSq e := by nlinarith only [hsq,hcs]
    by_contra! hbad
    exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_right hbad hep)

theorem zero_residual_unique (A : I → I → ℝ) (alpha : ℝ) (b x sol : I → ℝ)
    (ha : 0<alpha) (h : Coercive A alpha) (hs : forward A sol=b)
    (hr : residual A b x=fun _ => 0) : x=sol := by
  apply coercive_injective A alpha ha h
  rw [hs]
  funext i
  exact sub_eq_zero.mp (congrFun hr i)

end AxiomGeo.FiniteResidualBounds

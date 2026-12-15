import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.SparseProximal

/-- Exact real soft thresholding for a nonnegative L1 penalty. Objective
uses one half of squared Euclidean distance. The separable result is not
an assertion about convergence of a coupled sparse inverse iteration. -/
def shrink (t x : ℝ) : ℝ := if t < x then x-t else if x < -t then x+t else 0

def objective (t x u : ℝ) : ℝ := (u-x)^2/2+t*|u|

theorem positive_branch (t x : ℝ) (h : t<x) : shrink t x=x-t := by simp [shrink,h]

theorem negative_branch (t x : ℝ) (ht : 0≤t) (h : x < -t) : shrink t x=x+t := by
  have hn : ¬ t<x := by linarith
  simp [shrink,hn,h]

theorem zero_branch (t x : ℝ) (hl : -t≤x) (hh : x≤t) : shrink t x=0 := by
  simp [shrink,not_lt.mpr hh,not_lt.mpr hl]

theorem subgradient_certificate (t x : ℝ) (ht : 0<t) :
    ∃ s : ℝ, -1≤s ∧ s≤1 ∧ s*shrink t x=|shrink t x| ∧ shrink t x-x+t*s=0 := by
  by_cases hp : t<x
  · rw [positive_branch t x hp,abs_of_pos (sub_pos.mpr hp)]
    exact ⟨1,by norm_num,le_rfl,by ring,by ring⟩
  · by_cases hn : x < -t
    · rw [negative_branch t x ht.le hn,abs_of_neg (by linarith : x+t<0)]
      exact ⟨-1,le_rfl,by norm_num,by ring,by ring⟩
    · rw [zero_branch t x (le_of_not_gt hn) (le_of_not_gt hp)]
      refine ⟨x/t,?_,?_,by simp,?_⟩
      · apply (le_div_iff₀ ht).2; linarith
      · apply (div_le_iff₀ ht).2; linarith
      · have he : x/t*t=x := (div_mul_cancel₀ _ (ne_of_gt ht))
        nlinarith only [he]

theorem abs_support (s u : ℝ) (hl : -1≤s) (hh : s≤1) : s*u≤|u| := by
  by_cases hu : 0≤u
  · rw [abs_of_nonneg hu]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hu
  · rw [abs_of_neg (lt_of_not_ge hu)]
    have he := mul_le_mul_of_nonpos_right hl (le_of_not_ge hu)
    simpa only [neg_mul,one_mul] using he

theorem loss_gap (t x u : ℝ) (ht : 0<t) :
    (u-shrink t x)^2/2≤objective t x u-objective t x (shrink t x) := by
  obtain ⟨s,hl,hh,hs,hz⟩ := subgradient_certificate t x ht
  have h := abs_support s u hl hh
  have h1 := mul_nonneg ht.le (sub_nonneg.mpr h)
  have h2 := congrArg (fun a : ℝ => a*(u-shrink t x)) hz
  have h3 := congrArg (fun a : ℝ => t*a) hs
  unfold objective
  nlinarith only [h1,h2,h3]

theorem global_minimum (t x u : ℝ) (ht : 0<t) :
    objective t x (shrink t x)≤objective t x u := by
  linarith only [loss_gap t x u ht,sq_nonneg (u-shrink t x)]

theorem unique_minimum (t x u : ℝ) (ht : 0<t)
    (h : objective t x u=objective t x (shrink t x)) : u=shrink t x := by
  have hg := loss_gap t x u ht
  rw [h,sub_self] at hg
  have hz : (u-shrink t x)^2=0 := by nlinarith only [hg,sq_nonneg (u-shrink t x)]
  rw [pow_two] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

theorem zero_penalty (x : ℝ) : shrink 0 x=x := by
  by_cases hp : 0<x
  · simp [shrink,hp]
  · by_cases hn : x<0
    · simp [shrink,hp,hn]
    · have h : x=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      simp [shrink,h]

theorem separable_minimum {I : Type} [Fintype I] (t x u : I→ℝ) (ht : ∀ i, 0<t i) :
    (∑ i, objective (t i) (x i) (shrink (t i) (x i)))≤∑ i, objective (t i) (x i) (u i) :=
  Finset.sum_le_sum (fun i _ => global_minimum (t i) (x i) (u i) (ht i))

end AxiomGeo.SparseProximal

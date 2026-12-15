import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.ConditionalMoments
variable {I J : Type} [Fintype I] [Fintype J]

/-- Finite probability mixtures. Components can have their own normalized
conditional distributions. The following moment identities are exact finite
sum theorems, not a sampling-based calibration claim. -/
def mean (p x : I → ℝ) : ℝ := ∑ i, p i*x i

def variance (p x : I → ℝ) : ℝ := ∑ i, p i*(x i-mean p x)^2

theorem mean_constant (p : I → ℝ) (x : ℝ) (hp : (∑ i, p i)=1) : mean p (fun _ => x)=x := by
  unfold mean; rw [← Finset.sum_mul,hp,one_mul]

theorem centered_mean_zero (p x : I → ℝ) (hp : (∑ i, p i)=1) :
    mean p (fun i => x i-mean p x)=0 := by
  unfold mean
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul,sub_self]

theorem variance_nonnegative (p x : I → ℝ) (hp : ∀ i, 0≤p i) : 0≤variance p x := by
  unfold variance
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem mean_shift (p x : I → ℝ) (c : ℝ) (hp : (∑ i, p i)=1) :
    mean p (fun i => x i+c)=mean p x+c := by
  unfold mean; simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]

theorem variance_shift (p x : I → ℝ) (c : ℝ) (hp : (∑ i, p i)=1) :
    variance p (fun i => x i+c)=variance p x := by
  unfold variance; rw [mean_shift p x c hp]
  apply Finset.sum_congr rfl; intro i _; ring

theorem variance_shift_decomposition (p x : I → ℝ) (m : ℝ) (hp : (∑ i, p i)=1) :
    (∑ i, p i*(x i-m)^2)=variance p x+(mean p x-m)^2 := by
  let c := mean p x
  have he : (∑ i, p i*(x i-m)^2)=
      (∑ i, p i*(x i-c)^2)+2*(c-m)*(∑ i, p i*(x i-c))+(∑ i, p i)*(c-m)^2 := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hz : (∑ i, p i*(x i-c))=0 := centered_mean_zero p x hp
  rw [hz,hp] at he
  simpa only [c,variance,mul_zero,add_zero,one_mul] using he

def conditionalMean (p : I → J → ℝ) (x : I → J → ℝ) (i : I) : ℝ := mean (p i) (x i)

def jointMean (w : I → ℝ) (p x : I → J → ℝ) : ℝ := ∑ i, ∑ j, w i*p i j*x i j

theorem joint_mean (w : I → ℝ) (p x : I → J → ℝ) :
    jointMean w p x=mean w (conditionalMean p x) := by
  unfold jointMean mean conditionalMean
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem joint_normalized (w : I → ℝ) (p : I → J → ℝ) (hw : (∑ i, w i)=1)
    (hp : ∀ i, (∑ j, p i j)=1) : (∑ i, ∑ j, w i*p i j)=1 := by
  calc
    (∑ i, ∑ j, w i*p i j)=∑ i, w i := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum,hp i,mul_one]
    _=1 := hw

/-- Law of total variance with a normalized finite conditional law at every
state. Normalization of w is part of the probability model; algebraically
the identity also holds for arbitrary finite weights w. -/
theorem total_variance (w : I → ℝ) (p x : I → J → ℝ) (hp : ∀ i, (∑ j, p i j)=1) :
    (∑ i, ∑ j, w i*p i j*(x i j-jointMean w p x)^2)=
      (∑ i, w i*variance (p i) (x i))+variance w (conditionalMean p x) := by
  rw [joint_mean]
  unfold variance
  -- Avoid unfolding the inner variance before applying the one-component identity.
  have he (i : I) : (∑ j, w i*p i j*(x i j-mean w (conditionalMean p x))^2)=
      w i*((∑ j, p i j*(x i j-mean (p i) (x i))^2)+
        (conditionalMean p x i-mean w (conditionalMean p x))^2) := by
    have hs := variance_shift_decomposition (p i) (x i) (mean w (conditionalMean p x)) (hp i)
    change (∑ j, p i j*(x i j-mean w (conditionalMean p x))^2)=_ at hs
    calc
      (∑ j, w i*p i j*(x i j-mean w (conditionalMean p x))^2)=
          w i*(∑ j, p i j*(x i j-mean w (conditionalMean p x))^2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by rw [hs] <;> rfl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i,mul_add]

end AxiomGeo.ConditionalMoments

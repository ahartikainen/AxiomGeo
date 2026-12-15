import AxiomGeo.L2.FiniteProbability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.ModelEvidence
variable {M S : Type} [Fintype M] [Fintype S]

/-- Finite hierarchical model comparison, with model weights q, conditional
prior p and observation likelihood l. Conditional posterior is meaningful
only at models with positive evidence; joint posterior permits zero weight
models. This is not a continuous/transdimensional sampler. -/
def evidence (p l : M→S→ℝ) (m : M) : ℝ := FiniteProbability.evidence (p m) (l m)

def total (q : M→ℝ) (p l : M→S→ℝ) : ℝ := ∑ m, q m*evidence p l m

def joint (q : M→ℝ) (p l : M→S→ℝ) (m : M) (s : S) : ℝ := q m*p m s*l m s/total q p l

def modelWeight (q : M→ℝ) (p l : M→S→ℝ) (m : M) : ℝ := q m*evidence p l m/total q p l

theorem total_nonnegative (q : M→ℝ) (p l : M→S→ℝ) (hq : ∀ m, 0≤q m) (hp : ∀ m s, 0≤p m s)
    (hl : ∀ m s, 0≤l m s) : 0≤total q p l :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (hq m) (FiniteProbability.evidence_nonnegative _ _ (hp m) (hl m)))

theorem joint_nonnegative (q : M→ℝ) (p l : M→S→ℝ) (hq : ∀ m, 0≤q m) (hp : ∀ m s, 0≤p m s)
    (hl : ∀ m s, 0≤l m s) (m : M) (s : S) : 0≤joint q p l m s :=
  div_nonneg (mul_nonneg (mul_nonneg (hq m) (hp m s)) (hl m s)) (total_nonnegative q p l hq hp hl)

theorem marginal_model (q : M→ℝ) (p l : M→S→ℝ) (m : M) :
    (∑ s, joint q p l m s)=modelWeight q p l m := by
  unfold joint modelWeight evidence FiniteProbability.evidence
  rw [← Finset.sum_div,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro s _; ring

theorem model_normalized (q : M→ℝ) (p l : M→S→ℝ) (h : total q p l≠0) :
    (∑ m, modelWeight q p l m)=1 := by
  unfold modelWeight; rw [← Finset.sum_div]
  exact div_self h

theorem joint_normalized (q : M→ℝ) (p l : M→S→ℝ) (h : total q p l≠0) :
    (∑ m, ∑ s, joint q p l m s)=1 := by
  simp only [marginal_model]; exact model_normalized q p l h

theorem conditional_factorization (q : M→ℝ) (p l : M→S→ℝ) (m : M) (s : S)
    (he : evidence p l m≠0) :
    joint q p l m s=modelWeight q p l m*FiniteProbability.posterior (p m) (l m) s := by
  unfold joint modelWeight FiniteProbability.posterior
  change q m*p m s*l m s/total q p l=(q m*evidence p l m/total q p l)*(p m s*l m s/evidence p l m)
  have he1 : evidence p l m*(p m s*l m s/evidence p l m)=p m s*l m s := by
    rw [mul_comm,div_mul_cancel₀ _ he]
  calc
    q m*p m s*l m s/total q p l=q m*(evidence p l m*(p m s*l m s/evidence p l m))/total q p l := by rw [he1]; ring
    _ = _ := by ring

theorem zero_evidence_no_mass (q : M→ℝ) (p l : M→S→ℝ) (m : M) (he : evidence p l m=0) :
    modelWeight q p l m=0 := by simp [modelWeight,he]

theorem zero_prior_model (q : M→ℝ) (p l : M→S→ℝ) (m : M) (h : q m=0) :
    ∀ s, joint q p l m s=0 := by intro s; simp [joint,h]

end AxiomGeo.ModelEvidence

import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteProbability

variable {S : Type} [Fintype S]

def evidence (prior likelihood : S → ℝ) : ℝ := ∑ i, prior i*likelihood i

def posterior (prior likelihood : S → ℝ) (i : S) : ℝ := prior i*likelihood i/evidence prior likelihood

theorem evidence_nonnegative (prior likelihood : S → ℝ)
    (hp : ∀ i, 0 ≤ prior i) (hl : ∀ i, 0 ≤ likelihood i) :
    0 ≤ evidence prior likelihood := by
  unfold evidence
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hl i))

theorem evidence_positive_of_witness (prior likelihood : S → ℝ)
    (hp : ∀ i, 0 ≤ prior i) (hl : ∀ i, 0 ≤ likelihood i)
    (i : S) (hi : 0 < prior i*likelihood i) : 0 < evidence prior likelihood := by
  classical
  apply lt_of_lt_of_le hi
  unfold evidence
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (hl j)) (Finset.mem_univ i)

theorem posterior_normalized (prior likelihood : S → ℝ) (he : evidence prior likelihood ≠ 0) :
    (∑ i, posterior prior likelihood i) = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  change evidence prior likelihood/evidence prior likelihood = 1
  exact div_self he

theorem posterior_nonnegative (prior likelihood : S → ℝ)
    (hp : ∀ i, 0 ≤ prior i) (hl : ∀ i, 0 ≤ likelihood i) (i : S) :
    0 ≤ posterior prior likelihood i :=
  div_nonneg (mul_nonneg (hp i) (hl i)) (evidence_nonnegative prior likelihood hp hl)

theorem posterior_support (prior likelihood : S → ℝ) (i : S) (hp : prior i = 0 ∨ likelihood i = 0) :
    posterior prior likelihood i = 0 := by
  rcases hp with h|h <;> simp [posterior, h]

theorem uniform_likelihood_no_information (prior : S → ℝ) (c : ℝ)
    (hn : (∑ i, prior i) = 1) (hc : c ≠ 0) : posterior prior (fun _ => c) = prior := by
  have he : evidence prior (fun _ => c) = c := by
    unfold evidence
    rw [← Finset.sum_mul, hn, one_mul]
  funext i
  unfold posterior
  rw [he]
  field_simp [hc] <;> ring

theorem posterior_scale_invariant (prior likelihood : S → ℝ) (c : ℝ)
    (hc : c ≠ 0) (he : evidence prior likelihood ≠ 0) :
    posterior prior (fun i => c*likelihood i) = posterior prior likelihood := by
  have hh : evidence prior (fun i => c*likelihood i) = c*evidence prior likelihood := by
    unfold evidence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext i
  unfold posterior
  rw [hh]
  field_simp [hc,he] <;> ring

def expectation (p x : S → ℝ) : ℝ := ∑ i, p i*x i

theorem expectation_bounds (p x : S → ℝ) (lo hi : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : (∑ i, p i) = 1)
    (hx : ∀ i, lo ≤ x i ∧ x i ≤ hi) : lo ≤ expectation p x ∧ expectation p x ≤ hi := by
  have h1 : (∑ i, p i*lo) ≤ ∑ i, p i*x i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hp i))
  have h2 : (∑ i, p i*x i) ≤ ∑ i, p i*hi :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hp i))
  rw [← Finset.sum_mul, hn, one_mul] at h1 h2
  exact ⟨h1,h2⟩

/-- The second factorial moment follows from the already audited recurrence
and first moment. This is an infinite real series, not a truncated count table. -/
theorem poisson_factorial_second_has_sum (mean : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*Noise.poissonMass mean n) (mean^2) := by
  have hs : HasSum (fun n : ℕ => ((n:ℝ)*Noise.poissonMass mean n)*mean) (mean*mean) :=
    (DecayProbability.poisson_first_moment_has_sum mean).mul_right mean
  have he : (fun n : ℕ => (((n+1 : ℕ):ℝ)*(((n+1 : ℕ):ℝ)-1))*Noise.poissonMass mean (n+1)) =
      (fun n : ℕ => ((n:ℝ)*Noise.poissonMass mean n)*mean) := by
    funext n
    push_cast
    calc
      ((n:ℝ)+1)*((n:ℝ)+1-1)*Noise.poissonMass mean (n+1) =
          (n:ℝ)*(Noise.poissonMass mean (n+1)*((n:ℝ)+1)) := by ring
      _ = _ := by rw [Noise.poisson_mass_recurrence]; ring
  rw [← he, ← pow_two] at hs
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*Noise.poissonMass mean n) 1).1 hs
  simpa using h

theorem poisson_second_has_sum (mean : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^2*Noise.poissonMass mean n) (mean^2+mean) := by
  have h := (poisson_factorial_second_has_sum mean).add (DecayProbability.poisson_first_moment_has_sum mean)
  have he : (fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*Noise.poissonMass mean n +
      (n:ℝ)*Noise.poissonMass mean n) = (fun n : ℕ => (n:ℝ)^2*Noise.poissonMass mean n) := by
    funext n
    ring
  rw [he] at h
  exact h

theorem poisson_variance_has_sum (mean : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)-mean)^2*Noise.poissonMass mean n) mean := by
  have h1 := poisson_second_has_sum mean
  have h2 := (DecayProbability.poisson_first_moment_has_sum mean).mul_left (2*mean)
  have h3 := (DecayProbability.poisson_has_sum_one mean).mul_left (mean^2)
  have h := (h1.sub h2).add h3
  have he : (fun n : ℕ => (n:ℝ)^2*Noise.poissonMass mean n-
      (2*mean)*((n:ℝ)*Noise.poissonMass mean n) + mean^2*Noise.poissonMass mean n) =
      (fun n : ℕ => ((n:ℝ)-mean)^2*Noise.poissonMass mean n) := by
    funext n
    ring
  have hv : (mean^2+mean)-(2*mean)*mean+mean^2*1 = mean := by ring
  rw [he,hv] at h
  exact h

end AxiomGeo.FiniteProbability

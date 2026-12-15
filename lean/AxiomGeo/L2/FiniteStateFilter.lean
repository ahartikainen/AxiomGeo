import AxiomGeo.L2.FiniteProbability

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteStateFilter
variable {S T : Type} [Fintype S] [Fintype T]

/-- Markov prediction and likelihood update on finite state spaces, with
explicit row normalization (previous state first, next state second). -/
def Transition (P : S → T → ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j)=1)

def predict (P : S → T → ℝ) (p : S → ℝ) (j : T) : ℝ := ∑ i, p i*P i j

def update (P : S → T → ℝ) (p : S → ℝ) (likelihood : T → ℝ) : T → ℝ :=
  FiniteProbability.posterior (predict P p) likelihood

theorem predict_nonnegative (P : S → T → ℝ) (p : S → ℝ) (hP : Transition P)
    (hp : ∀ i, 0 ≤ p i) (j : T) : 0 ≤ predict P p j := by
  unfold predict
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hP.1 i j))

theorem predict_preserves_total (P : S → T → ℝ) (p : S → ℝ) (hP : Transition P) :
    (∑ j, predict P p j)=∑ i, p i := by
  unfold predict
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,hP.2 i,mul_one]

theorem predict_normalized (P : S → T → ℝ) (p : S → ℝ) (hP : Transition P)
    (hp : (∑ i, p i)=1) : (∑ j, predict P p j)=1 := by
  rw [predict_preserves_total P p hP,hp]

theorem update_nonnegative (P : S → T → ℝ) (p : S → ℝ) (l : T → ℝ) (hP : Transition P)
    (hp : ∀ i, 0 ≤ p i) (hl : ∀ j, 0 ≤ l j) (j : T) : 0 ≤ update P p l j :=
  FiniteProbability.posterior_nonnegative _ _ (predict_nonnegative P p hP hp) hl j

theorem update_normalized (P : S → T → ℝ) (p : S → ℝ) (l : T → ℝ)
    (he : FiniteProbability.evidence (predict P p) l ≠ 0) : (∑ j, update P p l j)=1 :=
  FiniteProbability.posterior_normalized _ _ he

theorem impossible_state_stays_zero (P : S → T → ℝ) (p : S → ℝ) (l : T → ℝ) (j : T)
    (h : ∀ i, p i*P i j=0) : update P p l j=0 := by
  unfold update
  apply FiniteProbability.posterior_support
  left
  unfold predict
  exact Finset.sum_eq_zero (fun i _ => h i)

theorem uninformative_update (P : S → T → ℝ) (p : S → ℝ) (hP : Transition P)
    (hp : (∑ i, p i)=1) (c : ℝ) (hc : c ≠ 0) : update P p (fun _ => c)=predict P p :=
  FiniteProbability.uniform_likelihood_no_information _ c (predict_normalized P p hP hp) hc

theorem same_transition_rows_same_prediction (P : S → T → ℝ) (p q : S → ℝ) (row : T → ℝ)
    (hP : ∀ i j, P i j=row j) (h : (∑ i, p i)=∑ i, q i) : predict P p=predict P q := by
  funext j
  unfold predict
  simp only [hP,← Finset.sum_mul,h]

end AxiomGeo.FiniteStateFilter

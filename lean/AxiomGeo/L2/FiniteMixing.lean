import AxiomGeo.L2.FiniteOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteMixing
variable {I : Type} [Fintype I]

/-- A finite nonnegative row-stochastic update. Weighted column balance
expresses extensive conservation with cell capacities, not equal volumes. -/
def RowStochastic (P : I → I → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j) = 1)

def Balanced (P : I → I → ℝ) (capacity : I → ℝ) : Prop :=
  ∀ j, (∑ i, capacity i*P i j) = capacity j

def step (P : I → I → ℝ) (u : I → ℝ) : I → ℝ := LinearIdentifiability.forward P u

def mass (c u : I → ℝ) : ℝ := ∑ i, c i*u i

theorem constant_preserved (P : I → I → ℝ) (a : ℝ) (h : RowStochastic P) :
    step P (fun _ => a) = fun _ => a := by
  funext i
  unfold step LinearIdentifiability.forward
  rw [← Finset.sum_mul, h.2 i, one_mul]

theorem order_preserved (P : I → I → ℝ) (u v : I → ℝ) (h : RowStochastic P)
    (huv : ∀ i, u i ≤ v i) (i : I) : step P u i ≤ step P v i := by
  unfold step LinearIdentifiability.forward
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (huv j) (h.1 i j)

theorem maximum_principle (P : I → I → ℝ) (u : I → ℝ) (lo hi : ℝ) (h : RowStochastic P)
    (hl : ∀ i, lo ≤ u i) (hh : ∀ i, u i ≤ hi) (i : I) : lo ≤ step P u i ∧ step P u i ≤ hi := by
  have h1 := order_preserved P (fun _ => lo) u h hl i
  have h2 := order_preserved P u (fun _ => hi) h hh i
  rw [constant_preserved P lo h] at h1
  rw [constant_preserved P hi h] at h2
  exact ⟨h1,h2⟩

theorem mass_preserved (P : I → I → ℝ) (capacity u : I → ℝ) (h : Balanced P capacity) :
    mass capacity (step P u) = mass capacity u := by
  unfold mass step LinearIdentifiability.forward
  calc
    (∑ i : I, capacity i*(∑ j : I, P i j*u j)) =
        ∑ i : I, ∑ j : I, (capacity i*P i j)*u j := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j : I, ∑ i : I, (capacity i*P i j)*u j := Finset.sum_comm
    _ = ∑ j : I, capacity j*u j := by
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul, h j]

theorem difference_step (P : I → I → ℝ) (u v : I → ℝ) :
    step P (fun i => u i-v i) = fun i => step P u i-step P v i :=
  LinearIdentifiability.forward_sub P u v

theorem sup_error_nonexpansion (P : I → I → ℝ) (u v : I → ℝ) (e : ℝ)
    (h : RowStochastic P) (he : ∀ i, |u i-v i| ≤ e) (i : I) :
    |step P u i-step P v i| ≤ e := by
  have hb := maximum_principle P (fun j => u j-v j) (-e) e h
    (fun j => (abs_le.mp (he j)).1) (fun j => (abs_le.mp (he j)).2) i
  rw [difference_step] at hb
  exact abs_le.mpr hb

def iterate (P : I → I → ℝ) : ℕ → (I → ℝ) → (I → ℝ)
  | 0, u => u
  | n+1, u => step P (iterate P n u)

theorem iterate_mass (P : I → I → ℝ) (capacity u : I → ℝ) (h : Balanced P capacity) (n : ℕ) :
    mass capacity (iterate P n u) = mass capacity u := by
  induction n with
  | zero => rfl
  | succ n ih => exact (mass_preserved P capacity (iterate P n u) h).trans ih

theorem iterate_stability (P : I → I → ℝ) (u v : I → ℝ) (e : ℝ)
    (h : RowStochastic P) (he : ∀ i, |u i-v i| ≤ e) (n : ℕ) :
    ∀ i, |iterate P n u i-iterate P n v i| ≤ e := by
  induction n with
  | zero => exact he
  | succ n ih => exact sup_error_nonexpansion P (iterate P n u) (iterate P n v) e h ih

end AxiomGeo.FiniteMixing

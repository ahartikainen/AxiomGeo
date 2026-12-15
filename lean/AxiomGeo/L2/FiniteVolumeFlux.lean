import AxiomGeo.L2.FiniteMixing

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.FiniteVolumeFlux
variable {I : Type} [Fintype I]

/-- Closed finite control volumes with symmetric nonnegative face
conductances. Capacity carries cell volumes and material storage. This
is a discrete diffusion/exchange model; continuum consistency requires
additional geometric hypotheses and a refinement proof. -/
def rate (k : I→I→ℝ) (u : I→ℝ) (i : I) : ℝ := ∑ j, k i j*(u j-u i)

def advance (k : I→I→ℝ) (c u : I→ℝ) (dt : ℝ) (i : I) : ℝ := u i+dt/c i*rate k u i

theorem total_flux_zero (k : I→I→ℝ) (u : I→ℝ) (hk : ∀ i j, k i j=k j i) :
    (∑ i, rate k u i)=0 := by
  unfold rate
  have h : (∑ i : I, ∑ j : I, k i j*(u j-u i))= -(∑ i : I, ∑ j : I, k i j*(u j-u i)) := by
    calc
      (∑ i : I, ∑ j : I, k i j*(u j-u i))=∑ j : I, ∑ i : I, k i j*(u j-u i) := Finset.sum_comm
      _ = ∑ j : I, ∑ i : I, -(k j i*(u i-u j)) := by
        apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
        rw [hk i j]; ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [h]

theorem capacity_balance (k : I→I→ℝ) (c u : I→ℝ) (dt : ℝ) (hc : ∀ i, c i≠0) (i : I) :
    c i*advance k c u dt i=c i*u i+dt*rate k u i := by
  unfold advance
  have h : c i*(dt/c i)=dt := by rw [mul_comm,div_mul_cancel₀ _ (hc i)]
  rw [mul_add,← mul_assoc,h]

theorem total_mass_preserved (k : I→I→ℝ) (c u : I→ℝ) (dt : ℝ)
    (hc : ∀ i, c i≠0) (hk : ∀ i j, k i j=k j i) :
    FiniteMixing.mass c (advance k c u dt)=FiniteMixing.mass c u := by
  unfold FiniteMixing.mass
  calc
    (∑ i, c i*advance k c u dt i)=∑ i, (c i*u i+dt*rate k u i) :=
      Finset.sum_congr rfl (fun i _ => capacity_balance k c u dt hc i)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,total_flux_zero k u hk,mul_zero,add_zero]

theorem constant_preserved (k : I→I→ℝ) (c : I→ℝ) (a dt : ℝ) :
    advance k c (fun _ => a) dt=fun _ => a := by funext i; simp [advance,rate]

theorem convex_form (k : I→I→ℝ) (c u : I→ℝ) (dt : ℝ) (i : I) :
    advance k c u dt i=(1-dt/c i*(∑ j, k i j))*u i+∑ j, (dt/c i*k i j)*u j := by
  have hr : rate k u i=(∑ j, k i j*u j)-(∑ j, k i j)*u i := by
    unfold rate; simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  unfold advance
  rw [hr,mul_sub,Finset.mul_sum]
  have h : (∑ j, dt/c i*(k i j*u j))=∑ j, (dt/c i*k i j)*u j := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h]; ring

theorem order_preserved (k : I→I→ℝ) (c u v : I→ℝ) (dt : ℝ)
    (hc : ∀ i, 0<c i) (ht : 0≤dt) (hk : ∀ i j, 0≤k i j)
    (hCFL : ∀ i, dt/c i*(∑ j, k i j)≤1) (huv : ∀ i, u i≤v i) (i : I) :
    advance k c u dt i≤advance k c v dt i := by
  rw [convex_form,convex_form]
  apply add_le_add (mul_le_mul_of_nonneg_left (huv i) (sub_nonneg.mpr (hCFL i)))
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_left (huv j) (mul_nonneg (div_nonneg ht (hc i).le) (hk i j))

theorem maximum_principle (k : I→I→ℝ) (c u : I→ℝ) (dt lo hi : ℝ)
    (hc : ∀ i, 0<c i) (ht : 0≤dt) (hk : ∀ i j, 0≤k i j)
    (hCFL : ∀ i, dt/c i*(∑ j, k i j)≤1) (hl : ∀ i, lo≤u i) (hh : ∀ i, u i≤hi) (i : I) :
    lo≤advance k c u dt i ∧ advance k c u dt i≤hi := by
  have h1 := order_preserved k c (fun _ => lo) u dt hc ht hk hCFL hl i
  have h2 := order_preserved k c u (fun _ => hi) dt hc ht hk hCFL hh i
  rw [constant_preserved] at h1 h2
  exact ⟨h1,h2⟩

end AxiomGeo.FiniteVolumeFlux

import AxiomGeo.L2.FiniteQuadratic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.GeneralRegularization
open LinearIdentifiability
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- General finite quadratic data/regularizer pair. R may be an incidence,
derivative, structural constraint or other rectangular matrix. The data
and penalty row spaces need not coincide. Positive row weights make the
common nullspace, rather than either individual rank, the decisive issue. -/
def energy (A : I → J → ℝ) (R : K → J → ℝ) (w : I → ℝ) (v : K → ℝ) (d : J → ℝ) : ℝ :=
  (∑ i, w i*(forward A d i)^2)+(∑ k, v k*(forward R d k)^2)

def loss (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x : J → ℝ) : ℝ :=
  (∑ i, w i*(forward A x i-y i)^2)+(∑ k, v k*(forward R x k-z k)^2)

def cross (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x d : J → ℝ) : ℝ :=
  (∑ i, w i*(forward A x i-y i)*forward A d i)+(∑ k, v k*(forward R x k-z k)*forward R d k)

theorem energy_nonnegative (A : I → J → ℝ) (R : K → J → ℝ) (w : I → ℝ) (v : K → ℝ) (d : J → ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ k, 0≤v k) : 0≤energy A R w v d := by
  unfold energy
  exact add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))
    (Finset.sum_nonneg (fun k _ => mul_nonneg (hv k) (sq_nonneg _)))

theorem weighted_zero_iff {T : Type} [Fintype T] (w x : T → ℝ) (hw : ∀ i, 0<w i) :
    (∑ i, w i*(x i)^2)=0 ↔ x=fun _ => 0 := by
  classical
  constructor
  · intro h; funext i
    have hb : w i*(x i)^2 ≤ ∑ j, w j*(x j)^2 :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)
    rw [h] at hb
    have hz := le_antisymm hb (mul_nonneg (hw i).le (sq_nonneg (x i)))
    have hs := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hw i))
    rw [pow_two] at hs
    exact (mul_eq_zero.mp hs).elim id id
  · intro h; rw [h]; simp

theorem energy_zero_iff_common_kernel (A : I → J → ℝ) (R : K → J → ℝ) (w : I → ℝ) (v : K → ℝ) (d : J → ℝ)
    (hw : ∀ i, 0<w i) (hv : ∀ k, 0<v k) : energy A R w v d=0 ↔
    forward A d=(fun _ => 0) ∧ forward R d=(fun _ => 0) := by
  unfold energy
  have h1 : 0≤∑ i, w i*(forward A d i)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have h2 : 0≤∑ k, v k*(forward R d k)^2 := Finset.sum_nonneg (fun k _ => mul_nonneg (hv k).le (sq_nonneg _))
  constructor
  · intro h
    exact ⟨(weighted_zero_iff w _ hw).1 (by linarith only [h,h1,h2]),
      (weighted_zero_iff v _ hv).1 (by linarith only [h,h1,h2])⟩
  · intro h; rw [h.1,h.2]; simp

theorem weighted_expansion {T : Type} [Fintype T] (w r s : T → ℝ) :
    (∑ i, w i*(r i+s i)^2)= (∑ i, w i*(r i)^2)+2*(∑ i, w i*r i*s i)+(∑ i, w i*(s i)^2) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem loss_expansion (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x d : J → ℝ) :
    loss A R w y v z (fun j => x j+d j)=loss A R w y v z x+2*cross A R w y v z x d+energy A R w v d := by
  unfold loss cross energy
  rw [forward_add,forward_add]
  have hA : (∑ i, w i*(forward A x i+forward A d i-y i)^2)=
      ∑ i, w i*((forward A x i-y i)+forward A d i)^2 := by
    apply Finset.sum_congr rfl; intro i _; ring
  have hR : (∑ k, v k*(forward R x k+forward R d k-z k)^2)=
      ∑ k, v k*((forward R x k-z k)+forward R d k)^2 := by
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hA,hR,weighted_expansion w (fun i => forward A x i-y i) (forward A d),
    weighted_expansion v (fun k => forward R x k-z k) (forward R d)]
  ring

theorem stationary_gap (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x d : J → ℝ)
    (h : ∀ u, cross A R w y v z x u=0) :
    loss A R w y v z (fun j => x j+d j)-loss A R w y v z x=energy A R w v d := by
  rw [loss_expansion,h d]; ring

theorem stationary_global_minimum (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x u : J → ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ k, 0≤v k) (h : ∀ d, cross A R w y v z x d=0) :
    loss A R w y v z x≤loss A R w y v z u := by
  let d : J → ℝ := fun j => u j-x j
  have he : (fun j => x j+d j)=u := by funext j; dsimp [d]; ring
  have hg := stationary_gap A R w y v z x d h
  rw [he] at hg
  have hn := energy_nonnegative A R w v d hw hv
  linarith only [hg,hn]

theorem unique_of_trivial_common_kernel (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x u : J → ℝ)
    (hw : ∀ i, 0<w i) (hv : ∀ k, 0<v k) (h : ∀ d, cross A R w y v z x d=0)
    (hk : ∀ d, forward A d=(fun _ => 0) → forward R d=(fun _ => 0) → d=(fun _ => 0))
    (heq : loss A R w y v z u=loss A R w y v z x) : u=x := by
  let d : J → ℝ := fun j => u j-x j
  have he : (fun j => x j+d j)=u := by funext j; dsimp [d]; ring
  have hg := stationary_gap A R w y v z x d h
  rw [he,heq,sub_self] at hg
  have hh := (energy_zero_iff_common_kernel A R w v d hw hv).1 hg.symm
  have hz := hk d hh.1 hh.2
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

theorem common_null_preserves_loss (A : I → J → ℝ) (R : K → J → ℝ) (w y : I → ℝ) (v z : K → ℝ) (x d : J → ℝ)
    (ha : forward A d=(fun _ => 0)) (hr : forward R d=(fun _ => 0)) :
    loss A R w y v z (fun j => x j+d j)=loss A R w y v z x := by
  unfold loss; rw [forward_add,forward_add,ha,hr]; simp

end AxiomGeo.GeneralRegularization

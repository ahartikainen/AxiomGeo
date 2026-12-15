import AxiomGeo.L2.ObservationComposition

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.JointResolution
open LinearIdentifiability
variable {I J K : Type} [Fintype J]

/-- Two observation modalities sharing a model. No empirical coupling law is
imposed. A common null direction is a witness of joint nonidentifiability. -/
def observe (A : I → J → ℝ) (B : K → J → ℝ) (x : J → ℝ) : (I → ℝ) × (K → ℝ) :=
  (forward A x,forward B x)

theorem joint_null_ambiguity (A : I → J → ℝ) (B : K → J → ℝ) (x d : J → ℝ)
    (ha : forward A d=fun _ => 0) (hb : forward B d=fun _ => 0) :
    observe A B (fun j => x j+d j)=observe A B x := by
  unfold observe
  rw [forward_add,forward_add,ha,hb]
  congr 1 <;> funext i <;> simp

theorem joint_equivalent_iff (A : I → J → ℝ) (B : K → J → ℝ) (x y : J → ℝ) :
    observe A B x=observe A B y ↔
    forward A (fun j => x j-y j)=(fun _ => 0) ∧ forward B (fun j => x j-y j)=(fun _ => 0) := by
  constructor
  · intro h
    have ha : forward A x=forward A y := congrArg Prod.fst h
    have hb : forward B x=forward B y := congrArg Prod.snd h
    exact ⟨(equivalent_iff_kernel A x y).1 ha,(equivalent_iff_kernel B x y).1 hb⟩
  · intro h
    have ha : forward A x=forward A y := (equivalent_iff_kernel A x y).2 h.1
    have hb : forward B x=forward B y := (equivalent_iff_kernel B x y).2 h.2
    unfold observe; rw [ha,hb]

theorem joint_injective_of_trivial_common_kernel (A : I → J → ℝ) (B : K → J → ℝ)
    (h : ∀ d, forward A d=(fun _ => 0) → forward B d=(fun _ => 0) → d=(fun _ => 0)) :
    Function.Injective (observe A B) := by
  intro x y he
  have hk := (joint_equivalent_iff A B x y).1 he
  have hd := h (fun j => x j-y j) hk.1 hk.2
  funext j
  exact sub_eq_zero.mp (congrFun hd j)

theorem joint_noninjective (A : I → J → ℝ) (B : K → J → ℝ) (d : J → ℝ)
    (ha : forward A d=(fun _ => 0)) (hb : forward B d=(fun _ => 0)) (hn : d ≠ fun _ => 0) :
    ¬ Function.Injective (observe A B) := by
  intro hi
  apply hn
  apply hi
  apply (joint_equivalent_iff A B d (fun _ => 0)).2
  simpa only [sub_zero] using And.intro ha hb

theorem first_identifiable_feature [Fintype I] (A : I → J → ℝ) (B : K → J → ℝ) (w : I → ℝ) :
    Inverse.Identifiable (observe A B) (fun x => ∑ i, w i*forward A x i) := by
  apply Inverse.identifiable_of_recovery (observe A B) _ (fun data => ∑ i, w i*data.1 i)
  intro x; rfl

theorem second_identifiable_feature [Fintype K] (A : I → J → ℝ) (B : K → J → ℝ) (w : K → ℝ) :
    Inverse.Identifiable (observe A B) (fun x => ∑ i, w i*forward B x i) := by
  apply Inverse.identifiable_of_recovery (observe A B) _ (fun data => ∑ i, w i*data.2 i)
  intro x; rfl

end AxiomGeo.JointResolution

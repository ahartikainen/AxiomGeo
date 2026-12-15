import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.RayleighSecular

/-- Homogeneous isotropic elastic half-space Rayleigh secular equation,
expressed in x=(c_R/c_S)^2 and k=(c_S/c_P)^2. We restrict k to [0,1/2],
as for positive shear modulus and nonnegative first Lamé parameter.
The physical equation is a model input; the polynomial reduction below
checks the nonzero subsonic branch, not the traction-free PDE derivation. -/
def secular (k x : ℝ) : ℝ := x^3-8*x^2+(24-16*k)*x-16*(1-k)

def unsquared (k x : ℝ) : Prop := (2-x)^2=4*Real.sqrt (1-x)*Real.sqrt (1-k*x)

theorem at_zero_negative (k : ℝ) (hk : k≤1/2) : secular k 0<0 := by unfold secular; nlinarith

theorem at_one_positive (k : ℝ) : secular k 1=1 := by unfold secular; ring

theorem difference_factor (k x y : ℝ) : secular k y-secular k x=
    (y-x)*(y^2+x*y+x^2-8*(y+x)+24-16*k) := by unfold secular; ring

theorem strictly_increasing (k x y : ℝ) (hk : k≤1/2) (hx : 0≤x) (hxy : x<y) (hy : y≤1) :
    secular k x<secular k y := by
  have hy0 : 0≤y := hx.trans hxy.le
  have hx1 : x<1 := hxy.trans_le hy
  have hsum : y+x<2 := by linarith
  have hbase : 0<y^2+x*y+x^2-8*(y+x)+24-16*k := by
    nlinarith only [hk,hsum,sq_nonneg x,sq_nonneg y,mul_nonneg hx hy0]
  have h := mul_pos (sub_pos.mpr hxy) hbase
  rw [← difference_factor] at h
  exact sub_pos.mp h

theorem unique_subsonic_root (k x y : ℝ) (hk : k≤1/2)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) (h1 : secular k x=0) (h2 : secular k y=0) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have hh := strictly_increasing k x y hk hx.1 h hy.2
    rw [h1,h2] at hh; exact (lt_irrefl _ hh).elim
  · exact h
  · have hh := strictly_increasing k y x hk hy.1 h hx.2
    rw [h1,h2] at hh; exact (lt_irrefl _ hh).elim

theorem root_exists (k : ℝ) (hk : k≤1/2) : ∃ x : ℝ, 0<x ∧ x<1 ∧ secular k x=0 := by
  have hc : ContinuousOn (secular k) (Set.Icc (0:ℝ) 1) := by
    unfold secular
    fun_prop
  have hm : (0:ℝ)∈Set.Icc (secular k 0) (secular k 1) :=
    ⟨(at_zero_negative k hk).le,by rw [at_one_positive]; norm_num⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc hm
  have hx0 : 0<x := by
    by_contra! h
    have hz : x=0 := le_antisymm h hx.1
    rw [hz] at he
    exact (ne_of_lt (at_zero_negative k hk)) he
  have hx1 : x<1 := by
    by_contra! h
    have hz : x=1 := le_antisymm hx.2 h
    rw [hz,at_one_positive] at he
    norm_num at he
  exact ⟨x,hx0,hx1,he⟩

theorem squared_residual (k x : ℝ) : (2-x)^4-16*(1-x)*(1-k*x)=x*secular k x := by unfold secular; ring

theorem physical_root_iff (k x : ℝ) (hk : 0≤k ∧ k≤1/2) (hx : 0<x ∧ x<1) :
    unsquared k x ↔ secular k x=0 := by
  have ha : 0≤1-x := by linarith only [hx.2]
  have hb : 0≤1-k*x := by
    have h := mul_le_mul_of_nonneg_left hx.2.le hk.1
    linarith only [h,hk.2]
  have hr : (4*Real.sqrt (1-x)*Real.sqrt (1-k*x))^2=16*(1-x)*(1-k*x) := by
    calc
      (4*Real.sqrt (1-x)*Real.sqrt (1-k*x))^2=16*(Real.sqrt (1-x))^2*(Real.sqrt (1-k*x))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hl : ((2-x)^2)^2=(2-x)^4 := by ring
  constructor
  · intro h; unfold unsquared at h
    have hs := congrArg (fun a : ℝ => a^2) h
    change ((2-x)^2)^2=(4*Real.sqrt (1-x)*Real.sqrt (1-k*x))^2 at hs
    rw [hl,hr] at hs
    have hp : x*secular k x=0 := by rw [← squared_residual,hs,sub_self]
    exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt hx.1)
  · intro h
    have hs := squared_residual k x
    rw [h,mul_zero] at hs
    have he : ((2-x)^2)^2=(4*Real.sqrt (1-x)*Real.sqrt (1-k*x))^2 := by
      rw [hl,hr]; exact sub_eq_zero.mp hs
    have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (Real.sqrt_nonneg (1-x))) (Real.sqrt_nonneg (1-k*x))
    unfold unsquared
    have hf : ((2-x)^2-(4*Real.sqrt (1-x)*Real.sqrt (1-k*x)))*
        ((2-x)^2+(4*Real.sqrt (1-x)*Real.sqrt (1-k*x)))=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with hdiff|hsum
    · exact sub_eq_zero.mp hdiff
    · linarith only [hsum,hn,sq_nonneg (2-x)]

theorem unique_physical_root (k : ℝ) (hk : 0≤k ∧ k≤1/2) : ∃! x : ℝ, 0<x ∧ x<1 ∧ unsquared k x := by
  obtain ⟨x,hx0,hx1,hx⟩ := root_exists k hk.2
  refine ⟨x,⟨hx0,hx1,(physical_root_iff k x hk ⟨hx0,hx1⟩).2 hx⟩,?_⟩
  intro y hy
  exact unique_subsonic_root k y x hk.2 ⟨hy.1.le,hy.2.1.le⟩ ⟨hx0.le,hx1.le⟩
    ((physical_root_iff k y hk ⟨hy.1,hy.2.1⟩).1 hy.2.2) hx

end AxiomGeo.RayleighSecular

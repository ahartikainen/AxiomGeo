import AxiomGeo.Physics.EMWaves

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.GPROffset

/-- Monostatic point reflector in a homogeneous isotropic medium; x is
horizontal offset from the reflector, not full transmitter-receiver spacing.
Slowness is positive and depth is nonnegative for physical interpretation. -/
def arrival (p z x : ℝ) : ℝ := 2*p*Real.sqrt (z^2+x^2)

def squared (p z x : ℝ) : ℝ := 4*p^2*(z^2+x^2)

def recoverSlownessSq (x1 x2 t1 t2 : ℝ) : ℝ := (t2^2-t1^2)/(4*(x2^2-x1^2))

def recoverDepthSq (p2 x t : ℝ) : ℝ := t^2/(4*p2)-x^2

theorem arrival_squared (p z x : ℝ) : arrival p z x ^ 2 = squared p z x := by
  unfold arrival squared
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg z) (sq_nonneg x))
  calc
    (2*p*Real.sqrt (z^2+x^2))^2 = 4*p^2*(Real.sqrt (z^2+x^2))^2 := by ring
    _ = _ := by rw [h]

theorem zero_offset (p z : ℝ) (hz : 0 ≤ z) : arrival p z 0 = 2*p*z := by
  unfold arrival
  simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hz]

theorem symmetric_offset (p z x : ℝ) : arrival p z (-x) = arrival p z x := by
  unfold arrival
  rw [show (-x)^2 = x^2 by ring]

theorem squared_moveout (p z x1 x2 : ℝ) :
    arrival p z x2 ^ 2-arrival p z x1 ^ 2 = 4*p^2*(x2^2-x1^2) := by
  rw [arrival_squared,arrival_squared]
  unfold squared
  ring

theorem recover_slowness (p z x1 x2 : ℝ) (hx : x2^2 ≠ x1^2) :
    recoverSlownessSq x1 x2 (arrival p z x1) (arrival p z x2) = p^2 := by
  unfold recoverSlownessSq
  rw [squared_moveout]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))).2
  ring

theorem recover_depth (p z x : ℝ) (hp : p ≠ 0) :
    recoverDepthSq (p^2) x (arrival p z x) = z^2 := by
  unfold recoverDepthSq
  rw [arrival_squared]
  unfold squared
  have hn : 4*p^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)
  have he : 4*p^2*(z^2+x^2)/(4*p^2) = z^2+x^2 := by
    apply (div_eq_iff hn).2
    ring
  rw [he]
  ring

theorem two_offset_identifiable (p q z w x1 x2 : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hz : 0 ≤ z) (hw : 0 ≤ w) (hx : x2^2 ≠ x1^2)
    (h1 : arrival p z x1 = arrival q w x1) (h2 : arrival p z x2 = arrival q w x2) : p = q ∧ z = w := by
  have hs := recover_slowness p z x1 x2 hx
  rw [h1,h2,recover_slowness q w x1 x2 hx] at hs
  have hprod : (p-q)*(p+q) = 0 := by nlinarith only [hs]
  have he : p=q := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (add_pos hp hq)))
  subst q
  have hd := recover_depth p z x1 (ne_of_gt hp)
  rw [h1,recover_depth p w x1 (ne_of_gt hp)] at hd
  constructor
  · rfl
  · by_cases hsum : z+w = 0
    · linarith
    · have hprod' : (z-w)*(z+w) = 0 := by nlinarith only [hd]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod').resolve_right hsum)

end AxiomGeo.GPROffset

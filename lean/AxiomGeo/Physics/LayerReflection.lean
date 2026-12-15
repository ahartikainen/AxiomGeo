import AxiomGeo.Physics.EMWaves

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.LayerReflection

/-- Real normal-incidence reflection amplitudes in a positive-impedance
lossless medium. The propagation factor t is a supplied real passive return
factor, not a derivation of the general complex layered transfer problem. -/
def interface (z1 z2 : ℝ) : ℝ := (z2-z1)/(z2+z1)

def compose (r s : ℝ) : ℝ := (r+s)/(1+r*s)

def returned (r t load : ℝ) : ℝ := compose r (t*load)

theorem interface_passive (z1 z2 : ℝ) (h1 : 0<z1) (h2 : 0<z2) : |interface z1 z2|<1 := by
  unfold interface
  rw [abs_div,abs_of_pos (add_pos h2 h1)]
  apply (div_lt_iff₀ (add_pos h2 h1)).2
  rw [one_mul,abs_lt]
  constructor <;> linarith

theorem interface_equal (z : ℝ) : interface z z=0 := by simp [interface]

theorem interface_reverse (z1 z2 : ℝ) : interface z1 z2 = -interface z2 z1 := by
  unfold interface
  rw [show z2-z1=-(z1-z2) by ring,neg_div,add_comm z2 z1]

theorem compose_denominator_positive (r s : ℝ) (hr : |r|<1) (hs : |s|<1) : 0<1+r*s := by
  have ha : |r*s|<1 := by
    rw [abs_mul]
    calc
      |r| * |s| ≤ 1*|s| := mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hs
  have h := (abs_lt.mp ha).1
  linarith only [h]

theorem compose_passive (r s : ℝ) (hr : |r|<1) (hs : |s|<1) : |compose r s|<1 := by
  have hp := compose_denominator_positive r s hr hs
  unfold compose
  rw [abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  rw [one_mul,abs_lt]
  have hr' := abs_lt.mp hr
  have hs' := abs_lt.mp hs
  constructor
  · nlinarith only [mul_pos (by linarith only [hr'.1] : 0<1+r) (by linarith only [hs'.1] : 0<1+s)]
  · nlinarith only [mul_pos (by linarith only [hr'.2] : 0<1-r) (by linarith only [hs'.2] : 0<1-s)]

theorem compose_zero (r : ℝ) : compose r 0=r := by simp [compose]

theorem matched_interface (s : ℝ) : compose 0 s=s := by simp [compose]

theorem returned_passive (r t load : ℝ) (hr : |r|<1) (ht : 0≤t) (ht' : t≤1) (hl : |load|<1) :
    |returned r t load|<1 := by
  unfold returned
  apply compose_passive r _ hr
  rw [abs_mul,abs_of_nonneg ht]
  calc
    t*|load|≤1*|load| := mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
    _<1 := by simpa only [one_mul] using hl

def stack : List (ℝ × ℝ) → ℝ → ℝ
  | [],load => load
  | p::ps,load => returned p.1 p.2 (stack ps load)

theorem stack_passive (layers : List (ℝ × ℝ)) (load : ℝ) (hl : |load|<1)
    (h : ∀ p ∈ layers, |p.1|<1 ∧ 0≤p.2 ∧ p.2≤1) : |stack layers load|<1 := by
  induction layers with
  | nil => exact hl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs := ih (fun q hq => h q (by simp [hq]))
    exact returned_passive p.1 p.2 _ hp.1 hp.2.1 hp.2.2 hs

theorem power_nonnegative (r : ℝ) (h : |r|≤1) : 0≤1-r^2 := by
  have h' := abs_le.mp h
  nlinarith only [mul_nonneg (by linarith only [h'.1] : 0≤1+r) (by linarith only [h'.2] : 0≤1-r)]

end AxiomGeo.LayerReflection

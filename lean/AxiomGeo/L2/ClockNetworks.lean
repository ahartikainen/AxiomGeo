import AxiomGeo.L2.CalibrationModels

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ClockNetworks

/-- Affine clocks with constant rate and offset. Transfer between two
clock coordinates does not assume a shared local origin. -/
def stamp (g b t : ℝ) : ℝ := g*t+b

def unstamp (g b y : ℝ) : ℝ := (y-b)/g

def transfer (g b h c y : ℝ) : ℝ := stamp h c (unstamp g b y)

theorem unstamp_stamp (g b t : ℝ) (hg : g ≠ 0) : unstamp g b (stamp g b t) = t := by
  unfold unstamp stamp
  apply (div_eq_iff hg).2
  ring

theorem stamp_unstamp (g b y : ℝ) (hg : g ≠ 0) : stamp g b (unstamp g b y) = y := by
  unfold stamp unstamp
  have h : ((y-b)/g)*g = y-b :=
    ((div_eq_iff hg).1 (rfl : (y-b)/g = (y-b)/g)).symm
  calc
    _ = ((y-b)/g)*g+b := by ring
    _ = _ := by rw [h]; ring

theorem transfer_correct (g b h c t : ℝ) (hg : g ≠ 0) :
    transfer g b h c (stamp g b t) = stamp h c t := by
  unfold transfer; rw [unstamp_stamp g b t hg]

theorem transfer_composes (g b h c j d y : ℝ) (hh : h ≠ 0) :
    transfer h c j d (transfer g b h c y) = transfer g b j d y := by
  unfold transfer
  rw [unstamp_stamp h c _ hh]

theorem transfer_identity (g b y : ℝ) (hg : g ≠ 0) : transfer g b g b y = y :=
  stamp_unstamp g b y hg

theorem corrected_difference (g b t s : ℝ) (hg : g ≠ 0) :
    unstamp g b t-unstamp g b s = (t-s)/g := by
  unfold unstamp
  rw [← sub_div]
  congr 1 <;> ring

theorem unknown_origin_ambiguity (g b t delta : ℝ) :
    stamp g (b-g*delta) (t+delta) = stamp g b t := by
  unfold stamp; ring

theorem correction_error_bound (g b t s : ℝ) (hg : 0 < g) (e : ℝ) (he : |t-s| ≤ e) :
    |unstamp g b t-unstamp g b s| ≤ e/g := by
  rw [corrected_difference g b t s (ne_of_gt hg), abs_div, abs_of_pos hg]
  exact div_le_div_of_nonneg_right he hg.le

end AxiomGeo.ClockNetworks

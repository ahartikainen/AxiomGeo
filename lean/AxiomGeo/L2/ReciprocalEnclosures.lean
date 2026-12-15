import AxiomGeo.L2.IntervalEnclosures

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ReciprocalEnclosures
open IntervalEnclosures

/-- A real enclosure separated from zero. These bounds are exact-real
mathematical contracts; they are not outward-rounded machine intervals. -/
def margin (a : Ball) : ℝ := |a.centre|-a.radius

theorem lower_abs (a : Ball) (x : ℝ) (hx : Contains a x) : margin a≤|x| := by
  have h := abs_add_le x (a.centre-x)
  rw [show x+(a.centre-x)=a.centre by ring] at h
  have he : |a.centre-x|=|x-a.centre| := by rw [show a.centre-x=-(x-a.centre) by ring,abs_neg]
  rw [he] at h
  change |x-a.centre|≤a.radius at hx
  unfold margin
  linarith only [h,hx]

theorem separated_nonzero (a : Ball) (x : ℝ) (hx : Contains a x) (h : 0<margin a) : x≠0 := by
  intro hz; subst x
  have hl := lower_abs a 0 hx
  rw [abs_zero] at hl
  exact (not_lt_of_ge hl) h

theorem centre_nonzero (a : Ball) (h : 0<margin a) : a.centre≠0 :=
  separated_nonzero a a.centre (contains_centre a) h

def reciprocal (a : Ball) : Ball := ⟨a.centre⁻¹,a.radius/(|a.centre| * max (margin a) 0),by
  exact div_nonneg a.radius_nonnegative (mul_nonneg (abs_nonneg _) (le_max_right _ _))⟩

theorem inverse_difference (x c : ℝ) (hx : x≠0) (hc : c≠0) :
    |x⁻¹-c⁻¹|=|x-c|/(|x| * |c|) := by
  have he : x⁻¹-c⁻¹=-(x-c)/(x*c) := by field_simp [hx,hc] <;> ring
  rw [he,abs_div,abs_neg,abs_mul]

theorem reciprocal_sound (a : Ball) (x : ℝ) (hx : Contains a x) (hm : 0<margin a) :
    Contains (reciprocal a) x⁻¹ := by
  have hc := centre_nonzero a hm
  have hxn := separated_nonzero a x hx hm
  have hca : 0<|a.centre| := abs_pos.mpr hc
  have hxa : 0<|x| := abs_pos.mpr hxn
  change |x⁻¹-a.centre⁻¹|≤a.radius/(|a.centre| * max (margin a) 0)
  rw [max_eq_left hm.le,inverse_difference x a.centre hxn hc]
  apply (div_le_iff₀ (mul_pos hxa hca)).2
  have hden : 0<|a.centre| * margin a := mul_pos hca hm
  have hd : |a.centre| * margin a≤|x| * |a.centre| := by
    rw [mul_comm (|x|)]
    exact mul_le_mul_of_nonneg_left (lower_abs a x hx) hca.le
  have hq : 0≤a.radius/(|a.centre| * margin a) := div_nonneg a.radius_nonnegative hden.le
  have hh := mul_le_mul_of_nonneg_left hd hq
  rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hh
  change |x-a.centre| ≤ a.radius at hx
  exact hx.trans hh

def divide (a b : Ball) : Ball := mul a (reciprocal b)

theorem division_sound (a b : Ball) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) (h : 0<margin b) :
    Contains (divide a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact mul_sound a (reciprocal b) x y⁻¹ hx (reciprocal_sound b y hy h)

end AxiomGeo.ReciprocalEnclosures

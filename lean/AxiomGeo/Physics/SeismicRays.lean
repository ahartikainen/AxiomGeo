import AxiomGeo.L2.Seismic

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.SeismicRays

/-- Slownesses p and q, q < p, for a faster lower layer. We represent the
critical angle by its sine and cosine rather than an angle branch. -/
def criticalSin (p q : ℝ) : ℝ := q/p

def criticalCos (p q : ℝ) : ℝ := Real.sqrt (1-(criticalSin p q)^2)

theorem critical_sin_positive (p q : ℝ) (hq : 0 < q) (hp : q < p) :
    0 < criticalSin p q := div_pos hq (lt_trans hq hp)

theorem critical_sin_lt_one (p q : ℝ) (hq : 0 < q) (hp : q < p) :
    criticalSin p q < 1 := (div_lt_one (lt_trans hq hp)).2 hp

theorem critical_cos_positive (p q : ℝ) (hq : 0 < q) (hp : q < p) :
    0 < criticalCos p q := by
  have hs := critical_sin_positive p q hq hp
  have ht := critical_sin_lt_one p q hq hp
  unfold criticalCos
  apply Real.sqrt_pos.2
  nlinarith only [mul_pos (sub_pos.mpr ht) (show 0 < 1+criticalSin p q by linarith)]

theorem critical_unit_circle (p q : ℝ) (hq : 0 < q) (hp : q < p) :
    criticalCos p q ^ 2 + criticalSin p q ^ 2 = 1 := by
  have hc := critical_cos_positive p q hq hp
  have hn : 0 ≤ 1 - criticalSin p q ^ 2 := by
    have hs := critical_sin_positive p q hq hp
    have ht := critical_sin_lt_one p q hq hp
    nlinarith only [mul_pos (sub_pos.mpr ht) (show 0 < 1+criticalSin p q by linarith)]
  unfold criticalCos
  rw [Real.sq_sqrt hn]
  ring

theorem snell_horizontal_slowness (p q : ℝ) (hp : 0 < p) :
    p * criticalSin p q = q := by
  unfold criticalSin
  field_simp [ne_of_gt hp]

/-- Horizontal distance of one leg in the upper layer. -/
def legOffset (h s c : ℝ) : ℝ := h*s/c

def legLength (h a : ℝ) : ℝ := Real.sqrt (h^2+a^2)

theorem critical_leg_offset_nonnegative (h s c : ℝ) (hh : 0 ≤ h) (hs : 0 ≤ s) (hc : 0 < c) :
    0 ≤ legOffset h s c := div_nonneg (mul_nonneg hh hs) hc.le

theorem critical_leg_length (h s c : ℝ) (hh : 0 ≤ h) (hc : 0 < c)
    (hu : c^2+s^2 = 1) : legLength h (legOffset h s c) = h/c := by
  have hn : 0 ≤ h/c := div_nonneg hh hc.le
  have he : h^2+(legOffset h s c)^2 = (h/c)^2 := by
    unfold legOffset
    calc
      _ = h^2*(c^2+s^2)/c^2 := by field_simp [ne_of_gt hc] <;> ring
      _ = _ := by rw [hu] <;> ring
  unfold legLength
  rw [he, Real.sqrt_sq hn]

/-- Cauchy's inequality for a unit ray direction, proved by the squared
orthogonal residual. No stationarity-only assumption is needed. -/
theorem unit_projection_bound (h a s c : ℝ) (hu : c^2+s^2 = 1) :
    h*c+a*s ≤ legLength h a := by
  have he : (h*c+a*s)^2 + (h*s-a*c)^2 = h^2+a^2 := by
    calc
      _ = (h^2+a^2)*(c^2+s^2) := by ring
      _ = _ := by rw [hu, mul_one]
  have hn : 0 ≤ legLength h a := Real.sqrt_nonneg _
  have hl : legLength h a ^ 2 = h^2+a^2 := Real.sq_sqrt (by positivity)
  by_contra! hbad
  have hp := mul_pos (sub_pos.mpr hbad) (show 0 < h*c+a*s+legLength h a by linarith)
  nlinarith only [hp, he, hl, sq_nonneg (h*s-a*c)]

/-- Each upper-layer leg is charged its travel time minus the horizontal
lower-layer time it replaces. The lower bound is attained by the critical ray. -/
theorem critical_leg_minimum (p q h a s c : ℝ) (hp : 0 < p)
    (hu : c^2+s^2 = 1) (hq : q = p*s) :
    p*h*c ≤ p*legLength h a-q*a := by
  have hb := mul_le_mul_of_nonneg_left (unit_projection_bound h a s c hu) hp.le
  rw [hq]
  nlinarith only [hb]

theorem critical_leg_attains (p q h s c : ℝ) (hh : 0 ≤ h) (hc : 0 < c)
    (hu : c^2+s^2 = 1) (hq : q = p*s) :
    p*legLength h (legOffset h s c)-q*legOffset h s c = p*h*c := by
  rw [critical_leg_length h s c hh hc hu, hq]
  unfold legOffset
  calc
    _ = p*h*(1-s^2)/c := by ring
    _ = p*h*c^2/c := by rw [show 1-s^2=c^2 by linarith only [hu]]
    _ = _ := by field_simp [ne_of_gt hc] <;> ring

/-- Travel time of a broken path with upper-layer horizontal legs a and b,
remaining horizontal segment along the lower interface. Its physical domain
requires h,a,b >= 0 and offset >= a+b. -/
def brokenTime (p q h offset a b : ℝ) : ℝ :=
  p*legLength h a + q*(offset-a-b) + p*legLength h b

def minHeadOffset (h s c : ℝ) : ℝ := 2*legOffset h s c

def criticalTime (p q h c offset : ℝ) : ℝ := q*offset+2*p*h*c

theorem broken_time_lower_bound (p q h offset a b s c : ℝ) (hp : 0 < p)
    (hu : c^2+s^2 = 1) (hq : q = p*s) :
    criticalTime p q h c offset ≤ brokenTime p q h offset a b := by
  have ha := critical_leg_minimum p q h a s c hp hu hq
  have hb := critical_leg_minimum p q h b s c hp hu hq
  unfold criticalTime brokenTime
  linarith only [ha,hb]

theorem critical_path_admissible (h s c offset : ℝ) (hh : 0 ≤ h) (hs : 0 ≤ s) (hc : 0 < c)
    (ho : minHeadOffset h s c ≤ offset) :
    0 ≤ legOffset h s c ∧ 0 ≤ offset-legOffset h s c-legOffset h s c := by
  refine ⟨critical_leg_offset_nonnegative h s c hh hs hc, ?_⟩
  unfold minHeadOffset at ho
  linarith only [ho]

theorem critical_path_attains (p q h s c offset : ℝ) (hh : 0 ≤ h) (hc : 0 < c)
    (hu : c^2+s^2 = 1) (hq : q = p*s) :
    brokenTime p q h offset (legOffset h s c) (legOffset h s c) =
      criticalTime p q h c offset := by
  have he := critical_leg_attains p q h s c hh hc hu hq
  unfold brokenTime criticalTime
  linarith only [he]

theorem critical_path_is_minimum (p q h s c offset a b : ℝ) (hp : 0 < p)
    (hh : 0 ≤ h) (hc : 0 < c) (hu : c^2+s^2 = 1) (hq : q = p*s) :
    brokenTime p q h offset (legOffset h s c) (legOffset h s c) ≤
      brokenTime p q h offset a b := by
  rw [critical_path_attains p q h s c offset hh hc hu hq]
  exact broken_time_lower_bound p q h offset a b s c hp hu hq

/-- The algebraic branch crossover is at or beyond the onset of the physical
head ray, for positive slowness, nonnegative depth and a critical direction. -/
theorem crossover_after_onset (p q h s c : ℝ) (hp : 0 < p) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hs1 : s < 1) (hc : 0 < c) (hu : c^2+s^2 = 1) (hq : q = p*s) :
    minHeadOffset h s c ≤ Seismic.crossoverOffset p q (2*p*h*c) := by
  have hd : 0 < p-q := by rw [hq]; nlinarith only [mul_pos hp (sub_pos.mpr hs1)]
  unfold minHeadOffset legOffset Seismic.crossoverOffset
  apply (le_div_iff₀ hd).2
  have heq : 2 * (h*s/c) * (p-q) = (2*h*s*(p-q))/c := by ring
  rw [heq]
  apply (div_le_iff₀ hc).2
  rw [hq]
  have haux : 0 ≤ 2*p*h*(1-s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.le) hh) (sub_nonneg.mpr hs1.le)
  have he : c^2 = 1-s^2 := by linarith only [hu]
  calc
    _ = 2*p*h*s*(1-s) := by ring
    _ ≤ 2*p*h*(1-s^2) := by nlinarith only [haux]
    _ = _ := by rw [← he]; ring

/-- The factor follows from the critical ray geometry and positive slowness. -/
theorem slowness_factor_from_direction (p q s c : ℝ) (hp : 0 < p) (hc : 0 ≤ c)
    (hu : c^2+s^2 = 1) (hq : q=p*s) :
    Real.sqrt (p^2-q^2) = p*c := by
  have he : p^2-q^2 = (p*c)^2 := by
    rw [hq]
    calc
      _ = p^2*(c^2+s^2)-(p*s)^2 := by rw [hu] <;> ring
      _ = _ := by ring
  rw [he, Real.sqrt_sq (mul_nonneg hp.le hc)]

theorem existing_critical_factor (upper lower : ℝ) (hu : 0 < upper) (hul : upper < lower) :
    Seismic.criticalFactor upper lower =
      (1/upper)*criticalCos (1/upper) (1/lower) := by
  have hl := lt_trans hu hul
  have hq : 0 < (1:ℝ)/lower := one_div_pos.mpr hl
  have hpq : (1:ℝ)/lower < 1/upper := by
    apply (div_lt_div_iff₀ hl hu).2
    simpa using hul
  have hp : 0 < (1:ℝ)/upper := one_div_pos.mpr hu
  have hc := critical_cos_positive (1/upper) (1/lower) hq hpq
  have hunit := critical_unit_circle (1/upper) (1/lower) hq hpq
  have hsnell := snell_horizontal_slowness (1/upper) (1/lower) hp
  unfold Seismic.criticalFactor
  have he : 1/upper^2-1/lower^2 = (1/upper)^2-(1/lower)^2 := by
    simp only [div_pow, one_pow]
  rw [he]
  exact slowness_factor_from_direction (1/upper) (1/lower) _ _ hp hc.le hunit hsnell.symm

theorem existing_head_time (upper lower h offset : ℝ) (hu : 0 < upper) (hul : upper < lower) :
    Seismic.headWaveTime lower (Seismic.criticalFactor upper lower) h offset =
      criticalTime (1/upper) (1/lower) h (criticalCos (1/upper) (1/lower)) offset := by
  rw [existing_critical_factor upper lower hu hul]
  unfold Seismic.headWaveTime Seismic.interceptTime criticalTime
  ring

end AxiomGeo.SeismicRays

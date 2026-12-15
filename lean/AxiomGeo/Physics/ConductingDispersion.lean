import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ConductingDispersion

/-- Passive square-root branch of the conducting homogeneous dispersion
relation, with phasor convention exp(i*k*z-i*omega*t). A = mu*eps*omega^2,
B = mu*sigma*omega >= 0. The real/imaginary parts of k satisfy k^2=A+iB.
This is the algebraic plane-wave dispersion relation, not the general
conductive Maxwell boundary problem. -/
def magnitude (A B : ℝ) : ℝ := Real.sqrt (A^2+B^2)
def phase (A B : ℝ) : ℝ := Real.sqrt ((magnitude A B+A)/2)
def attenuation (A B : ℝ) : ℝ := Real.sqrt ((magnitude A B-A)/2)

theorem magnitude_square (A B : ℝ) : (magnitude A B)^2=A^2+B^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg A) (sq_nonneg B))

theorem magnitude_ge_abs (A B : ℝ) : |A|≤magnitude A B := by
  have hm := magnitude_square A B
  have hn : 0≤magnitude A B := Real.sqrt_nonneg _
  have ha := abs_nonneg A
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (by linarith only [h,hn,ha] : 0<|A|+magnitude A B)
  rw [← sq_abs A] at hm
  nlinarith only [hm,hp,sq_nonneg B]

theorem branch_nonnegative (A B : ℝ) : 0≤phase A B ∧ 0≤attenuation A B :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩

theorem phase_square (A B : ℝ) : (phase A B)^2=(magnitude A B+A)/2 := by
  unfold phase
  have h := (abs_le.mp (magnitude_ge_abs A B)).1
  apply Real.sq_sqrt
  linarith only [h]

theorem attenuation_square (A B : ℝ) : (attenuation A B)^2=(magnitude A B-A)/2 := by
  unfold attenuation
  have h := (abs_le.mp (magnitude_ge_abs A B)).2
  apply Real.sq_sqrt
  linarith only [h]

theorem real_dispersion (A B : ℝ) : (phase A B)^2-(attenuation A B)^2=A := by
  rw [phase_square,attenuation_square]; ring

theorem imaginary_dispersion (A B : ℝ) (hB : 0≤B) : 2*phase A B*attenuation A B=B := by
  have hp := (branch_nonnegative A B).1
  have ha := (branch_nonnegative A B).2
  have hs : (2*phase A B*attenuation A B)^2=B^2 := by
    calc
      (2*phase A B*attenuation A B)^2=4*(phase A B)^2*(attenuation A B)^2 := by ring
      _ = _ := by
        rw [phase_square,attenuation_square]
        calc
          4*((magnitude A B+A)/2)*((magnitude A B-A)/2)=(magnitude A B)^2-A^2 := by ring
          _=B^2 := by rw [magnitude_square]; ring
  have hn : 0≤2*phase A B*attenuation A B := mul_nonneg (mul_nonneg (by norm_num) hp) ha
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hgt
  · have hh := mul_pos (sub_pos.mpr hlt) (by linarith only [hlt,hn,hB] : 0<B+2*phase A B*attenuation A B)
    nlinarith only [hs,hh]
  · have hh := mul_pos (sub_pos.mpr hgt) (by linarith only [hgt,hn,hB] : 0<2*phase A B*attenuation A B+B)
    nlinarith only [hs,hh]

theorem phase_at_least_attenuation (A B : ℝ) (hA : 0≤A) : attenuation A B≤phase A B := by
  have hp := (branch_nonnegative A B).1
  have ha := (branch_nonnegative A B).2
  have h := real_dispersion A B
  by_contra! hb
  have hm := mul_pos (sub_pos.mpr hb) (by linarith only [hb,hp,ha] : 0<attenuation A B+phase A B)
  nlinarith only [h,hA,hm]

theorem lossless_limit (A : ℝ) (hA : 0≤A) : phase A 0=Real.sqrt A ∧ attenuation A 0=0 := by
  have hm : magnitude A 0=A := by
    unfold magnitude
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hA]
  unfold phase attenuation
  rw [hm,show (A+A)/2=A by ring,sub_self,zero_div,Real.sqrt_zero]
  exact ⟨rfl,rfl⟩

theorem propagation_passive (A B z : ℝ) (hz : 0≤z) : Real.exp (-attenuation A B*z)≤1 := by
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (branch_nonnegative A B).2 hz]

end AxiomGeo.ConductingDispersion

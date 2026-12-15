import AxiomGeo.L2.Linear2

set_option autoImplicit false

namespace AxiomGeo.Linear2Reference

/-- Exact rational reference solve. A singular matrix is rejected; no
conditioning or finite-precision claim is implicit in this branch. -/
def solve (a b c d r s : ℚ) : Option (ℚ × ℚ) :=
  if Linear2.determinant a b c d = 0 then none else
    some (Linear2.cramerX a b c d r s, Linear2.cramerY a b c d r s)

theorem singular_rejected (a b c d r s : ℚ) (h : Linear2.determinant a b c d = 0) :
    solve a b c d r s = none := by
  simp [solve, h]

theorem nonsingular_result (a b c d r s : ℚ) (h : Linear2.determinant a b c d ≠ 0) :
    solve a b c d r s = some (Linear2.cramerX a b c d r s, Linear2.cramerY a b c d r s) := by
  simp [solve, h]

theorem accepted_nonsingular (a b c d r s u v : ℚ) (h : solve a b c d r s = some (u,v)) :
    Linear2.determinant a b c d ≠ 0 := by
  intro hz
  simp [solve, hz] at h

theorem solve_sound (a b c d r s u v : ℚ) (h : solve a b c d r s = some (u,v)) :
    a*u+b*v = r ∧ c*u+d*v = s := by
  have hn := accepted_nonsingular a b c d r s u v h
  rw [nonsingular_result a b c d r s hn] at h
  have he := Option.some.inj h
  have hu : Linear2.cramerX a b c d r s = u := congrArg Prod.fst he
  have hv : Linear2.cramerY a b c d r s = v := congrArg Prod.snd he
  rw [← hu, ← hv]
  exact ⟨Linear2.first_equation a b c d r s hn, Linear2.second_equation a b c d r s hn⟩

theorem solve_complete (a b c d r s u v : ℚ) (hd : Linear2.determinant a b c d ≠ 0)
    (h₁ : a*u+b*v = r) (h₂ : c*u+d*v = s) : solve a b c d r s = some (u,v) := by
  rw [nonsingular_result a b c d r s hd]
  have h := Linear2.unique_solution a b c d (Linear2.cramerX a b c d r s) (Linear2.cramerY a b c d r s) u v hd
    ((Linear2.first_equation a b c d r s hd).trans h₁.symm)
    ((Linear2.second_equation a b c d r s hd).trans h₂.symm)
  rw [h.1,h.2]

theorem real_correspondence (a b c d r s u v : ℚ) (h : solve a b c d r s = some (u,v)) :
    (a:ℝ)*(u:ℝ)+(b:ℝ)*(v:ℝ) = (r:ℝ) ∧ (c:ℝ)*(u:ℝ)+(d:ℝ)*(v:ℝ) = (s:ℝ) := by
  have he := solve_sound a b c d r s u v h
  exact ⟨by exact_mod_cast he.1, by exact_mod_cast he.2⟩

theorem real_nonsingular (a b c d r s u v : ℚ) (h : solve a b c d r s = some (u,v)) :
    Linear2.determinant (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) ≠ 0 := by
  have hn := accepted_nonsingular a b c d r s u v h
  unfold Linear2.determinant at hn ⊢
  exact_mod_cast hn

theorem real_error_certificate (a b c d r s u v : ℚ) (x y : ℝ)
    (h : solve a b c d r s = some (u,v)) :
    |x-(u:ℝ)| ≤ (|(d:ℝ)| * |Linear2.residual1 (a:ℝ) (b:ℝ) x y (r:ℝ)| +
      |(b:ℝ)| * |Linear2.residual2 (c:ℝ) (d:ℝ) x y (s:ℝ)|) / |Linear2.determinant (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ)| ∧
    |y-(v:ℝ)| ≤ (|(c:ℝ)| * |Linear2.residual1 (a:ℝ) (b:ℝ) x y (r:ℝ)| +
      |(a:ℝ)| * |Linear2.residual2 (c:ℝ) (d:ℝ) x y (s:ℝ)|) / |Linear2.determinant (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ)| := by
  have he := real_correspondence a b c d r s u v h
  have hn := real_nonsingular a b c d r s u v h
  exact ⟨Linear2.first_error_bound _ _ _ _ x y _ _ _ _ hn he.1 he.2,
    Linear2.second_error_bound _ _ _ _ x y _ _ _ _ hn he.1 he.2⟩

theorem exact_fixture : solve 2 1 1 3 5 5 = some (2,1) := by
  apply solve_complete
  · norm_num [Linear2.determinant]
  · norm_num
  · norm_num

theorem singular_fixture : solve 1 2 2 4 3 6 = none := by
  apply singular_rejected
  norm_num [Linear2.determinant]

end AxiomGeo.Linear2Reference

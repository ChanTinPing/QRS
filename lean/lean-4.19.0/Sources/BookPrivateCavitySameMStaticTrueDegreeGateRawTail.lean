module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawCoefficient
public import BookPrivateCavitySameMStaticTrueDegreeGateMarkRosterUsed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section
variable {I : Type*}

theorem degree_gate_one_marks_length (L : List I) :
    (degreeGateOneMarks L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [degreeGateOneMarks, ih]

theorem degree_gate_two_marks_length_bound (L : List I) :
    (degreeGateTwoMarks L).length ≤ L.length ^ 2 := by
  induction L with
  | nil => simp [degreeGateTwoMarks]
  | cons x L ih =>
    simp only [degreeGateTwoMarks, List.length_append, List.length_map,
      degree_gate_one_marks_length, List.length_cons]
    nlinarith only [ih]

theorem degree_gate_deep_curvature_abs (L : List I) (D : I → I → Bool)
    (F : I → I → List I → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ (m n : I) (R : List I), (m,n,R) ∈ degreeGateTwoMarks L →
      D m n = true → |F m n R| ≤ B) :
    |2 * ((degreeGateTwoMarks L).map fun z =>
      if D z.1 z.2.1 then F z.1 z.2.1 z.2.2 else 0).sum| ≤
      2 * ((L.length : ℝ)^2 * B) := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f : I × I × List I → ℝ := fun z =>
    if D z.1 z.2.1 then F z.1 z.2.1 z.2.2 else 0
  have hf : ∀ z ∈ degreeGateTwoMarks L, |f z| ≤ B := by
    rintro ⟨m,n,R⟩ hz
    by_cases hd : D m n = true
    · simpa [f, hd] using hF m n R hz hd
    · simpa [f, hd] using hB
  have hsum (S : List (I × I × List I)) (h : ∀ z ∈ S, |f z| ≤ B) :
      |(S.map f).sum| ≤ (S.length : ℝ) * B := by
    induction S with
    | nil => simp
    | cons x S ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le _ _).trans (by
        have h₁ := h x List.mem_cons_self
        have h₂ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
        linarith)
  exact (hsum _ hf).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast degree_gate_two_marks_length_bound L) hB)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

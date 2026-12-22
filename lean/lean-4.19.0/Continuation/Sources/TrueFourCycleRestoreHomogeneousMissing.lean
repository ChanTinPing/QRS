module

public import TrueFourCycleRestoreHomogeneousFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

/-- An unobserved slot contributes b exactly. On present slots the
    centered homogeneous read is merely bounded by one. -/
theorem restore_homogeneous_missing_product (R : Finset (Fin 4)) (b : ℝ)
    (hb : b∈Icc (0:ℝ) 1) (X : Fin 4→ℝ)
    (hB : ∀ i,|X i|≤1) (hA : ∀ i∉R,X i=-b) :
    |∏ i,X i|≤b^((Finset.univ\R).card) := by
  rw [Finset.abs_prod,←Finset.prod_sdiff (subset_univ R)]
  have h0 : (∏ i∈Finset.univ\R,|X i|) = b^((Finset.univ\R).card) := by
    rw [←prod_const]
    refine prod_congr rfl fun i hi=>?_
    rw [hA i (mem_sdiff.mp hi).2,abs_neg,abs_of_nonneg hb.1]
  rw [h0]
  have h1 : (∏ i∈R,|X i|)≤1 := prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hB i)
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hb.1 _)).trans_eq (mul_one _)

/-- If the physical triangle occupies its three required edges, both
    of its rim edges are present. In its signed term they may be
    replaced by factors 1 for the sole purpose of extracting missing
    powers from the other two slots. -/
theorem restore_one_axis_passive_pair_missing
    (R : Finset (Fin 4)) (b : ℝ) (hb : b∈Icc (0:ℝ) 1)
    (X : Fin 4→ℝ) (hB : ∀ i,|X i|≤1) (hA : ∀ i∉R,X i=-b)
    (h0 : (0:Fin 4)∈R) (h1 : (1:Fin 4)∈R) :
    |X 2*X 3|≤b^((Finset.univ\R).card) := by
  let Y (i : Fin 4) := if i.val<2 then (1:ℝ) else X i
  have hY (i : Fin 4) : |Y i|≤1 := by unfold Y; split <;> simp_all
  have hZ (i : Fin 4) (hi : i∉R) : Y i=-b := by
    have hI : ¬i.val<2 := by
      by_contra h
      have hi' : i=0 ∨ i=1 := by fin_cases i <;> simp_all
      exact hi (hi'.elim (fun h=>h.symm ▸ h0) (fun h=>h.symm ▸ h1))
    change (if i.val < 2 then 1 else X i) = -b
    rw [ite_eq_right hI, hA i hi]
  have hh := restore_homogeneous_missing_product R b hb Y hY hZ
  simpa [Y,Fin.prod_univ_four] using hh

theorem restore_other_axis_passive_pair_missing
    (R : Finset (Fin 4)) (b : ℝ) (hb : b∈Icc (0:ℝ) 1)
    (X : Fin 4→ℝ) (hB : ∀ i,|X i|≤1) (hA : ∀ i∉R,X i=-b)
    (h2 : (2:Fin 4)∈R) (h3 : (3:Fin 4)∈R) :
    |X 0*X 1|≤b^((Finset.univ\R).card) := by
  let Y (i : Fin 4) := if 2 ≤ i.val then (1:ℝ) else X i
  have hY (i : Fin 4) : |Y i|≤1 := by unfold Y; split <;> simp_all
  have hZ (i : Fin 4) (hi : i∉R) : Y i=-b := by
    have hI : ¬(2 ≤ i.val) := by
      by_contra h
      have hi' : i=2 ∨ i=3 := by fin_cases i <;> simp_all
      exact hi (hi'.elim (fun h=>h.symm ▸ h2) (fun h=>h.symm ▸ h3))
    simp [Y,hI,hA i hi]
  have hh := restore_homogeneous_missing_product R b hb Y hY hZ
  simpa [Y,Fin.prod_univ_four] using hh

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeInitialFreshGeometry
@[expose] public section

/-! Pay once per marked time, not once per component resource.
The two retained singleton assays of a named factor contribute
two Q limits at its one time, whereas an ordinary private factor
has an actual paired Q² assay. A skipped mark has no row. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem two_singletons_or_one_pair_purchase_one_weight {J : Type*} [Fintype J] [DecidableEq J]
    {m : ℕ} (slot : J→Fin m) (paid : Finset (Fin m)) (D : ℝ) (hD : 0≤D)
    (t : Fin m→ℝ) (ht : ∀ j,0≤t j) (M : J→ℝ≥0∞)
    (lost : ∀ j,j∉paid → ∀ x,slot x≠j)
    (hKind : ∀ j∈paid,
      (∃ a, (Finset.univ.filter (fun x=>slot x=j))={a} ∧ M a≤8*weightENN D (t j)) ∨
      (∃ a b,a≠b ∧ (Finset.univ.filter (fun x=>slot x=j))={a,b} ∧
        M a≤ENNReal.ofReal (4*benchmark D (t j)) ∧ M b≤ENNReal.ofReal (4*benchmark D (t j)))) :
    (∏ j,M j) ≤ (16:ℝ≥0∞)^paid.card * ∏ j∈paid,weightENN D (t j) := by
  classical
  rw [←Fintype.prod_fiberwise slot M]
  let f (j : Fin m) := ∏ x ∈ Finset.univ.filter (fun x=>slot x=j),M x
  have hCut : (∏ j,f j) = ∏ j∈paid,f j := by
    exact Finset.prod_subset (Finset.subset_univ paid) (fun j _ hj=>by
      have h : (Finset.univ.filter (fun x=>slot x=j))=∅ := by
        ext a
        simp [lost j hj a]
      simp [f,h]) |>.symm
  have hRewrite : (∏ j : Fin m,∏ i : {x : J // slot x=j},M i.val)=∏ j,f j := by
    apply Finset.prod_congr rfl
    intro j _
    symm
    exact Finset.prod_subtype (Finset.univ.filter (fun x=>slot x=j)) (fun x=>by simp) M
  rw [hRewrite]
  rw [hCut,←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro j hj
  rcases hKind j hj with ⟨a,hA,hM⟩|⟨a,b,hNe,hAB,hMa,hMb⟩
  · have h : f j=M a := by simp [f,hA]
    rw [h]
    exact hM.trans (mul_le_mul_right' (by norm_num) _)
  · unfold f
    rw [hAB,Finset.prod_insert (by simp [hNe]),Finset.prod_singleton]
    exact (named_pair_from_two_retained_singleton_envelopes hD (ht j) (by norm_num : (0:ℝ)≤4)
      (by norm_num : (0:ℝ)≤4) (M a) (M b) hMa hMb).trans_eq (by norm_num)

end
end JSP960.TrueFourCycle


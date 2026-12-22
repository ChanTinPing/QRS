module

public import TrueFourCycleMaskRankMarginal
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem literal_rim_edges_are_native {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    labelledOrdinaryRimEdge v.val j =
      nativeRimEdges (v.val 0) (v.val 1) (v.val 2) (v.val 3) j := by
  fin_cases j <;> simp [labelledOrdinaryRimEdge,nativeRimEdges]

theorem native_literals_recover_finite_sector_marginals
    (n : ℕ) (v : DirectFourLabels n) (h : PrefixTrace (lowerCommonSteps n)) (j : Fin 4) :
    let T := physicalCompleteOffers n
    let g := host (physicalCompleteGraph n) h
    let rim := nativeRimEdges (v.val 0) (v.val 1) (v.val 2) (v.val 3)
    nativeDirectLiteralRimOn n v j h=suffixMarginal (suffixLaw T g) (terminalRimReadout T g rim) j ∧
    nativeDirectLiteralRimOff n v j h=
      suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g (v.val 0) (v.val 1) (v.val 2) (v.val 3)) j := by
  classical
  intro T g rim
  let os := suffixCatalog T g
  have hE := literal_rim_edges_are_native v j
  constructor
  · unfold nativeDirectLiteralRimOn suffixMarginal terminalRimReadout suffixTerminal terminalGraph
    dsimp only
    simpa [List.filter_true,hE,os,T,g,rim,rankList] using
      rawResourceMarginal_eq_rank_filtered T g (fun _=>true) (labelledOrdinaryRimEdge v.val j)
  · have hV : directNamedRoots v=
      ({(v.val 0).val,(v.val 1).val,(v.val 2).val,(v.val 3).val}:Finset ℕ) := by
      simpa [rotatedRoot] using direct_rotated_roots v 0
    let p := fun U=> !nativeRimInternal (v.val 0) (v.val 1) (v.val 2) (v.val 3) U
    have hOs : nativeDirectOffRoster n (directNamedRoots v) h=os.filter p := by
      unfold nativeDirectOffRoster nativeAllInternalOff
      change os.filter (fun U=>decide (¬faceVerts U⊆directNamedRoots v))=os.filter p
      congr 1
      funext U
      by_cases hIns : faceVerts U⊆directNamedRoots v <;>
        simp [p,nativeRimInternal,←hV,hIns]
    change rawResourceMarginal (nativeDirectOffRoster n (directNamedRoots v) h).toFinset g
      (labelledOrdinaryRimEdge v.val j) 1=_
    rw [hOs]
    have hMarginal := rawResourceMarginal_eq_rank_filtered T g p (labelledOrdinaryRimEdge v.val j)
    simp only [hE] at hMarginal
    rw [hE]
    refine hMarginal.trans ?_
    unfold suffixMarginal nativeRimOffReadout nativeRimOffGraph
    congr 1

private theorem direct_four_inj_iff_distinct {n : ℕ} (v : Fin 4→Fin n) :
    Function.Injective v↔distinctCycle (v 0) (v 1) (v 2) (v 3) := by
  constructor
  · intro hv
    exact ⟨fun h=>(by decide : (0:Fin 4)≠1) (hv h),
      fun h=>(by decide : (0:Fin 4)≠2) (hv h),fun h=>(by decide : (0:Fin 4)≠3) (hv h),
      fun h=>(by decide : (1:Fin 4)≠2) (hv h),fun h=>(by decide : (1:Fin 4)≠3) (hv h),
      fun h=>(by decide : (2:Fin 4)≠3) (hv h)⟩
  · rintro ⟨h01,h02,h03,h12,h13,h23⟩ i j h
    fin_cases i <;> fin_cases j <;> simp_all

theorem cycleFold_eq_direct_label_sum (n : ℕ) (F : Fin n→Fin n→Fin n→Fin n→ℝ) :
    cycleFold F=∑ v : DirectFourLabels n,F (v.val 0) (v.val 1) (v.val 2) (v.val 3) := by
  classical
  let e : (Fin 4→Fin n)≃(Fin n×Fin n×Fin n×Fin n) :=
    ⟨fun v=>(v 0,v 1,v 2,v 3),fun t=>![t.1,t.2.1,t.2.2.1,t.2.2.2],
      by intro v; funext j; fin_cases j <;> rfl,by intro u; rfl⟩
  have h1 : cycleFold F =
      ∑ t : Fin n×Fin n×Fin n×Fin n,
        if distinctCycle t.1 t.2.1 t.2.2.1 t.2.2.2 then F t.1 t.2.1 t.2.2.1 t.2.2.2 else 0 := by
    unfold cycleFold
    simp only [Fintype.sum_prod_type]
  rw [h1,←Equiv.sum_comp e]
  change (∑ v : Fin 4 → Fin n,
    if distinctCycle (v 0) (v 1) (v 2) (v 3) then F (v 0) (v 1) (v 2) (v 3) else 0) = _
  simp_rw [←direct_four_inj_iff_distinct]
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

/-- The independent correction used to change the ledger's baseline
has exactly one copy, with a centered absolute debt on literal
ordered rims. The arbitrary center p (predicted or realized) occurs
on both worlds and nowhere inside the suffix marginal. -/
theorem native_independent_intervention_le_literal_debt (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (p : ℝ) :
    let T := physicalCompleteOffers n
    let g := host (physicalCompleteGraph n) h
    |cycleFold (nativeRimIndependentOn (n:=n) T g p)-
        cycleFold (nativeRimIndependentOff (n:=n) T g p)|≤
      nativeDirectLiteralProductDebt n p h := by
  classical
  intro T g
  rw [cycleFold_eq_direct_label_sum,cycleFold_eq_direct_label_sum,←Finset.sum_sub_distrib]
  unfold nativeDirectLiteralProductDebt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro v _
  unfold nativeRimIndependentOn nativeRimIndependentOff
  have hon (j : Fin 4) := (native_literals_recover_finite_sector_marginals n v h j).1
  have hoff (j : Fin 4) := (native_literals_recover_finite_sector_marginals n v h j).2
  simp only [T,g,←hon,←hoff,le_refl]

end
end JSP960.TrueFourCycle

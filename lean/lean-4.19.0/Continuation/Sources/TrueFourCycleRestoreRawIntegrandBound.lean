module

public import TrueFourCycleRestoreRankChamber
public import TrueFourCycleRestorePacketCoverage
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem restore_rim_endpoints_in_labels {n : ℕ} (v : HigherOffTuple n) (i : Fin 4) :
    let a := v.1
    let b := v.2.1
    let c := v.2.2.1
    let d := v.2.2.2
    let e := nativeRimEdges a b c d i
    e.1∈restoreRimVertices a b c d ∧ e.2∈restoreRimVertices a b c d := by
  intro a b c d e
  have h (x y : ℕ) (hx : x∈restoreRimVertices a b c d) (hy : y∈restoreRimVertices a b c d) :
      (edge x y).1∈restoreRimVertices a b c d ∧ (edge x y).2∈restoreRimVertices a b c d := by
    rcases le_total x y with h|h
    · rw [edge_of_le h]
      exact ⟨hx,hy⟩
    · rw [edge_comm x y,edge_of_le h]
      exact ⟨hy,hx⟩
  fin_cases i <;> apply h <;> simp [restoreRimVertices]

theorem restore_literal_order_abs_bound {n : ℕ} (v : HigherOffTuple n) (g : Graph)
    (F : Finset Edge) (hF : restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2=F)
    (b : ℝ) (hb : b∈Icc (0:ℝ) 1) (L : List Offer) :
    |restoreLiteralOrderScore g b v.1 v.2.1 v.2.2.1 v.2.2.2 L|≤
      2*b^((Finset.univ\higherOffCellLive v F).card) := by
  let R := higherOffCellLive v F
  let e := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2
  let x (i : Fin 4) := bit (decide (e i∈(scan g L).1))
  let y (i : Fin 4) := bit (decide (e i∈
    (scan g (restoreExterior (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) L)).1))
  have hId (i : Fin 4) (hi : i∉R) : e i∉g := by
    intro he
    have hM : e i∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 := by
      unfold restoreRimSeed JSP960.BookJointSurvival.within
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr he,restore_rim_endpoints_in_labels v i⟩
    exact hi (mem_filter.mpr ⟨mem_univ _,hF ▸ hM⟩)
  have hB (P : Prop) [Decidable P] : bit (decide P)∈Icc (0:ℝ) 1 := by by_cases h : P <;> simp [bit,h]
  exact restore_centered_delta_missing_slot R b x y hb
    (fun i hi=>by have hz : e i∉(scan g L).1 := fun h=>hId i hi (mem_of_mem_scan _ _ h)
                  simp [x,hz,bit])
    (fun i hi=>by have hz : e i∉(scan g (restoreExterior
                     (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) L)).1 :=
                     fun h=>hId i hi (mem_of_mem_scan _ _ h)
                  simp [y,hz,bit])
    (fun _=>hB _) (fun _=>hB _)

theorem restore_literal_raw_clock_integrable {n : ℕ} (v : HigherOffTuple n)
    (all : Finset Offer) (g : Graph) (b : ℝ) :
    Integrable (restoreClockScore (suffixCatalog all g)
      (restoreLiteralOrderScore g b v.1 v.2.1 v.2.2.1 v.2.2.2))
      (PriorityClockLaw.clockMeasure clockMeasure) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  unfold restoreClockScore PriorityClockLaw.clockMeasure
  apply integrable_finset_sum
  intro r _
  exact (integrable_const _).indicator (PriorityClockLaw.measurable_chamber r)

theorem restore_literal_clock_raw_abs_ae {n : ℕ} (v : HigherOffTuple n)
    (all : Finset Offer) (g : Graph) (b : ℝ) (hb : b∈Icc (0:ℝ) 1)
    (F : Finset Edge) (hF : restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2=F) :
    ∀ᵐ x ∂(PriorityClockLaw.clockMeasure clockMeasure),
      |restoreClockScore (suffixCatalog all g)
        (restoreLiteralOrderScore g b v.1 v.2.1 v.2.2.1 v.2.2.2) x|≤
        2*b^((Finset.univ\higherOffCellLive v F).card) := by
  filter_upwards [restore_full_iid_ranks_strictly_inside (suffixCatalog all g)] with x hx
  obtain ⟨r,hr,_⟩ := hx
  rw [restore_clock_score_on_chamber _ _ r x hr]
  exact restore_literal_order_abs_bound v g F hF b hb (rankList r)

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleRestoreNoInternal
public import TrueFourCycleRestoreMissingSlot
public import TrueFourCycleRestoreNativeZeroExtra
public import TrueFourCycleHigherOffActualRimCellWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly Finset Set
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 850000 in
theorem restore_raw_abs_missing_bound {n : ℕ} (all : Finset Offer) (g : Graph) (q : ℝ)
    (hq : q∈Icc (0:ℝ) 1) (v : HigherOffTuple n) (F : Finset Edge)
    (hF : restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2=F) :
    |nativeRimRestoreTerm all g q v.1 v.2.1 v.2.2.1 v.2.2.2|≤
      2*q^((Finset.univ\higherOffCellLive v F).card) := by
  let e := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2
  let L := higherOffCellLive v F
  let D := suffixLaw all g
  let ON (r : SuffixRanks all g) := terminalRimReadout all g e r
  let OFF (r : SuffixRanks all g) := nativeRimOffReadout all g v.1 v.2.1 v.2.2.1 v.2.2.2 r
  let f (r : SuffixRanks all g) := (∏ i,(ON r i-q))-(∏ i,(OFF r i-q))
  have hCov (i : Fin 4) : (e i).1∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (e i).2∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    have he (a b : ℕ) (ha : a∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2)
        (hb : b∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2) :
        (edge a b).1∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
        (edge a b).2∈restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2 := by
      rcases le_total a b with h|h
      · rw [edge_of_le h]; exact ⟨ha,hb⟩
      · rw [edge_comm,edge_of_le h]; exact ⟨hb,ha⟩
    fin_cases i <;> apply he <;> simp [restoreRimVertices]
  have hGone (i : Fin 4) (hi : i∉L) : e i∉g := by
    intro h
    have hM : e i∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr h,hCov i⟩
    exact hi (mem_filter.mpr ⟨mem_univ _,hF ▸ hM⟩)
  have h0 (r : SuffixRanks all g) (i : Fin 4) (hi : i∉L) : ON r i=0 ∧ OFF r i=0 := by
    have hN : e i∉suffixTerminal all g r := fun hm=>hGone i hi (mem_of_mem_scan _ _ hm)
    have hO : e i∉nativeRimOffGraph all g v.1 v.2.1 v.2.2.1 v.2.2.2 r :=
      fun hm=>hGone i hi (mem_of_mem_scan _ _ hm)
    exact ⟨by simp [ON,terminalRimReadout,hN,bit],by simp [OFF,nativeRimOffReadout,e,hO,bit]⟩
  have hBool (p : Bool) : bit p∈Icc (0:ℝ) 1 := by cases p <;> norm_num [bit]
  have hf (r : SuffixRanks all g) : |f r|≤2*q^((Finset.univ\L).card) :=
    restore_centered_delta_missing_slot L q (ON r) (OFF r) hq (fun i hi=>(h0 r i hi).1)
      (fun i hi=>(h0 r i hi).2)
      (fun i=>by unfold ON terminalRimReadout; exact hBool _)
      (fun i=>by unfold OFF nativeRimOffReadout; exact hBool _)
  change |mean D f|≤2*q^((Finset.univ\L).card)
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r∈D.outcomes,D.weight r*(2*q^((Finset.univ\L).card)) := by
      apply sum_le_sum
      intro r hr
      rw [abs_mul,abs_of_nonneg (D.weight_nonneg r hr)]
      exact mul_le_mul_of_nonneg_left (hf r) (D.weight_nonneg r hr)
    _ = _ := by rw [←sum_mul,D.total,one_mul]

end
end JSP960.TrueFourCycle

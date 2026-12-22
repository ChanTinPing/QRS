module

public import TrueFourCycleRestoreMasterCoupling
public import TrueFourCycleRestoreRankRelistedLeaf
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookJointSurvival.FirstRead JSP960.BookJointSurvival.PhysicalInvocation
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival
open scoped Classical
noncomputable section

set_option maxHeartbeats 1050000 in
/-- Same original rank and the decoded root banks. This proves the
    genuine physical leaf relations only on the common zero-extra
    event; the decoded bank remains iid on the full law. -/
theorem restore_actual_master_all_leaves {n J : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) (hg : g.Nodup) (F : Finset Edge) {D η : ℝ}
    (R : RestoreRimPrefixPacket a b c d all g F J D η)
    (hFull : ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,R.edges i=e) :
    let off := nativeRimInternal a b c d
    let os := suffixCatalog all g
    let ext := restoreExterior off os
    let k := nativeTerminalDepth n
    let I := Address (Fin J) g ext k
    let P := actualPresentation (Fin J) g ext k (restore_external_suffix_eligible a b c d all g)
    ∃ dec : Tape I (OfferType ext) ℝ→Tape I (OfferType ext) ℝ,
      MeasurePreserving dec (PriorityClockLaw.clockMeasure clockMeasure)
        (PriorityClockLaw.clockMeasure clockMeasure) ∧
      ∀ᵐ z : RestoreMaster I off os ∂restoreMasterLaw I off os clockMeasure,
        let x := restoreMasterPhysical z
        let y := restoreMasterExterior z
        let prio := physicalTapeExtend os x
        let priv := fun o : I=>(dec z.2) (.inl o)
        higherOffTerminalClockGate k y →
        extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
          (mixedTrace P k (restoreRimJobs R.edges k y))=∅ →
        ∃ r : RestoreRanks os, x∈PriorityClockLaw.chamber r ∧
          (rankList r).Perm os ∧ (rankList r).Pairwise (fun T U=>prio T<prio U) ∧
          (∀ T∈rankList r,prio T∈Ioo (0:ℝ) 1) ∧
          (∀ e : Edge,coversFocus (restoreRimVertices a b c d) {e} → ∀ t≤(1:ℝ),
            untouched g (rankList r) prio e t ↔
              restoreForceSafe off g (rankList r) prio {e} t ∧
                untouched g (restoreExterior off (rankList r)) prio e t) ∧
          ∀ i : Fin J,∀ t≤(1:ℝ),
            untouched g (restoreExterior off (rankList r)) prio (R.edges i).val t ↔
              (timed priv catalog nextCall k (restoreRoot R.edges k i) t).2=true := by
  intro off os ext k I P
  let cs := restoreRootSlots (os:=ext) R.edges k
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  obtain ⟨dec,hLaw,hPins⟩ := restore_native_tape_full_measured clockMeasure k 1 cs
  refine ⟨dec,hLaw,?_⟩
  have hMaster := restore_master_reproduction (A:=I) (off:=off) (os:=os) clockMeasure
  filter_upwards [hMaster.quasiMeasurePreserving.ae (restore_full_iid_ranks_strictly_inside os)] with z hz
  intro x y prio priv hGate hZero
  obtain ⟨r,hr,hUnit⟩ := hz
  let L := rankList r
  let get : I→ℝ := fun o=>z.2 (.inr o.2)
  have hPrio (u : OfferType ext) : rawReplicaPriority ext y (fun _=>0) u.val=prio u.val := by
    change (if h : u.val∈ext.toFinset then y (⟨u.val,h⟩,0) else 0)=prio u.val
    rw [dite_eq_left u.property]
    change z.2 (.inr u)=physicalTapeExtend os x (restoreExternalOfferEmb off u).val
    rw [physicalTapeExtend_apply]
    exact (restore_master_physical_off z u).symm
  have hGet : (fun o : I=>rawReplicaPriority ext y (fun _=>0) o.2.val)=get := by
    funext o
    rw [hPrio]
    change physicalTapeExtend os x (restoreExternalOfferEmb off o.2).val=z.2 (.inr o.2)
    rw [physicalTapeExtend_apply]
    exact restore_master_physical_off z o.2
  have hPhysGet : prio∘P.kind=get := by
    funext o
    change physicalTapeExtend os x (restoreExternalOfferEmb off o.2).val = z.2 (.inr o.2)
    rw [physicalTapeExtend_apply]
    exact restore_master_physical_off z o.2
  have hPerm : L.Perm os := rankList_perm_roster (suffixCatalog_nodup all g) r
  have hPermExt : ext.Perm (restoreExterior off L) := (hPerm.filter _).symm
  have hSorted : L.Pairwise (fun T U=>prio T<prio U) := rankList_strictly_ordered hr
  have hCap : ¬rawOfferWalkWithin ext.toFinset prio k := by
    intro h
    apply hGate.2.2 (fun _=>0)
    obtain ⟨ls,hl,hL,hC,hOrder⟩ := h
    exact ⟨ls,hl,hL,hC,hOrder.imp_of_mem (fun ha hb hh=>by
      rw [hPrio ⟨_,hL _ ha⟩,hPrio ⟨_,hL _ hb⟩]
      exact hh)⟩
  have hzOff : extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
      (restoreCompleteWord (prio∘P.kind) P.catalog P.next k 1 cs)=∅ := by
    rw [hPhysGet,←hGet]
    exact (congrArg (fun W=>extraSnapshot P (restoreRimSeed g a b c d)
      (restoreRimVertices a b c d) W)
      (restore_roster_word_eq_paid_word R.edges k k y (restore_external_suffix_eligible a b c d all g))).symm.trans hZero
  have hOn := restore_actual_rank_relisted_all_cut_leaves a b c d g hg R.canonical
    L ext hPermExt prio hSorted R.edges k le_rfl hFull
    (restore_external_suffix_eligible a b c d all g) hzOff hCap
  refine ⟨r,hr,hPerm,hSorted,hUnit,hOn,?_⟩
  intro i t ht
  let Q := restoreRelistPresentation P hPermExt
  let u := restoreRoot (os:=ext) R.edges k i
  have hp : ∀ T,(Q.data u).parent=some T → prio T=t := by
    rw [show (Q.data u).parent=none from rfl]
    simp
  have hNo' := genuine_rawReach_excluded_by_offer_cap P prio k u t hCap
  have hTrue := timed_actual_of_exhaustion Q hg prio (hSorted.filter _) k u t hNo' hp
  have hf : (Q.data u).focus={(R.edges i).val} := restore_rim_root_focus (os:=ext) R.edges k i
  rw [hf] at hTrue
  have hE : (timed get catalog nextCall k u t).2=true ↔
      untouched g (restoreExterior off L) prio (R.edges i).val t := by
    change (timed (prio∘P.kind) catalog nextCall k u t).2=true ↔
      ChronologicalScan.focusAlive g (restoreExterior off L) prio {(R.edges i).val} t at hTrue
    simpa only [hPhysGet,ChronologicalScan.focusAlive,Finset.mem_singleton,forall_eq] using hTrue
  have hC := restore_actual_declared_clean_noConflict a b c d all g R.edges R.edge_inside
    k k le_rfl R.canonical y hZero
  have hFree : NoConflict (fun o : I => o.2.val)
      ((restoreAllScanners (catalog ∘ nextCall) k 1 (cs.map catalog)).run get).1 := by
    rw [←hGet]
    exact hC
  have hPins' := hPins z.2 hFree u (List.mem_ofFn.mpr ⟨i,rfl⟩) t ht
  exact hE.symm.trans (by rw [hPins'])
end
end JSP960.TrueFourCycle

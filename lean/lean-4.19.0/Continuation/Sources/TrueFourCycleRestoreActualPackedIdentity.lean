module

public import TrueFourCycleRestoreNamedCleanScore
public import TrueFourCycleRestoreActualCellCompare
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival
open scoped Classical
noncomputable section

def restoreNamedMark {off : Offer→Bool} {os : List Offer}
    (f : RestoreNamed off os→ℝ) (T : Offer) : ℝ :=
  if h : T∈os.toFinset ∧ off T=true then f ⟨⟨T,h.1⟩,h.2⟩ else 0

theorem restore_master_named_mark_exact {A : Type*} {off : Offer→Bool} {os : List Offer}
    (z : RestoreMaster A off os) (T : Offer) (hT : off T=true) :
    physicalTapeExtend os (restoreMasterPhysical z) T=restoreNamedMark z.1 T := by
  by_cases h : T∈os.toFinset
  · rw [physicalTapeExtend_apply os (restoreMasterPhysical z) (⟨T,h⟩ : OfferType os)]
    unfold restoreNamedMark restoreMasterPhysical
    rw [dite_eq_left ⟨h,hT⟩]
    have hBox : (restoreLiteralSplit off os).symm (⟨T,h⟩ : OfferType os) =
        .inl ⟨⟨T,h⟩,hT⟩ := by apply (restoreLiteralSplit off os).injective; simp; rfl
    exact congrArg (Sum.elim z.1 (fun e=>z.2 (.inr e))) hBox
  · simp [physicalTapeExtend,restoreNamedMark,h]

set_option maxHeartbeats 1400000 in
/-- A literal one-diagonal cell transfers to independent private root
    lifetimes and the unchanged pair of potential gate marks. This is
    a clean-tape identity; averaging over the clean subset is not used. -/
theorem restore_actual_one_diagonal_packed_ae {n J : ℕ}
    (a b c d : Fin n) (all : Finset Offer) (g : Graph) (hg : g.Nodup) (F : Finset Edge) {D η : ℝ}
    (R : RestoreRimPrefixPacket a b c d all g F J D η)
    (hFull : ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,R.edges i=e)
    (hd : distinctCycle a b c d) (hAbsent : edge b.val d.val∉g)
    (k₀ : ℕ) (hk₀ : k₀+1=nativeTerminalDepth n) (q : ℝ)
    (hActive : ∃ U∈suffixCatalog all g,nativeRimInternal a b c d U=true) :
    let off := nativeRimInternal a b c d
    let os := suffixCatalog all g
    let ext := restoreExterior off os
    let ban := restoreRimBan a b c d os
    let hExt : ext=trimOffers os ban := restore_exterior_eq_trim a b c d os
    let k := nativeTerminalDepth n
    let I := Address (Fin J) g ext k
    let M := RestoreMaster I off os
    let ν := restoreMasterLaw I off os clockMeasure
    let P := actualPresentation (Fin J) g ext k (restore_external_suffix_eligible a b c d all g)
    ∃ T U : Offer, faceVerts T={a.val,b.val,c.val} ∧ faceVerts U={a.val,c.val,d.val} ∧
    ∃ dec : Tape I (OfferType ext) ℝ→Tape I (OfferType ext) ℝ,
      let pack (z : M) :=
        (z.1,fun i=>restoreTaggedPrivateLife ban hExt i (R.edges i) k₀ (fun u=>dec z.2 (.inl u)))
      let ref (z : M) :=
        let lifeOf := restorePhysicalPrivateLife R.edges (pack z).2
        let life := fun i=>lifeOf (nativeRimEdges a b c d i)
        restorePackedRimScore q (fun i=>decide (nativeRimEdges a b c d i∈g)) life
          (lifeOf (edge a.val c.val)) (restoreNamedMark z.1 T) (restoreNamedMark z.1 U)
          (decide (T∈os)) (decide (U∈os))
      MeasurePreserving pack ν ((Measure.pi fun _ : RestoreNamed off os=>clockMeasure).prod
        (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=k) ban k₀ (R.edges i))) ∧
      ∀ᵐ z ∂ν,
        let x := restoreMasterPhysical z
        let y := restoreMasterExterior z
        higherOffTerminalClockGate k y →
        extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
          (mixedTrace P k (restoreRimJobs R.edges k y))=∅ →
        restoreClockScore os (restoreLiteralOrderScore g q a b c d) x=ref z := by
  intro off os ext ban hExt k I M ν P
  obtain ⟨T,U,hT,hU,hTU,_,hOnly⟩ := restore_single_diagonal_shapes a b c d g hd hAbsent
  have hIT : off T=true := by
    apply decide_eq_true
    rw [hT]
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp
  have hIU : off U=true := by
    apply decide_eq_true
    rw [hU]
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp
  obtain ⟨dec,hDec,hLeaf⟩ := restore_actual_master_all_leaves a b c d all g hg F R hFull
  let pack (z : M) :=
    (z.1,fun i=>restoreTaggedPrivateLife ban hExt i (R.edges i) k₀ (fun u=>dec z.2 (.inl u)))
  have hP : MeasurePreserving pack ν ((Measure.pi fun _ : RestoreNamed off os=>clockMeasure).prod
      (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=k) ban k₀ (R.edges i))) :=
    (restore_rebased_tagged_life_law (N:=RestoreNamed off os) ban hExt R.edges k₀).comp
      (restore_master_decoded_named_and_private clockMeasure dec hDec)
  refine ⟨T,U,hT,hU,dec,hP,?_⟩
  have hNoTie := hP.quasiMeasurePreserving.ae
    (restore_real_private_cut_not_tied (N:=RestoreNamed off os) ban R.edges k₀)
  filter_upwards [hLeaf,hNoTie] with z hz hn
  intro x y hGate hZero
  obtain ⟨r,hr,hPerm,hS,hTime,hForce,hBits⟩ := hz hGate hZero
  let L := rankList r
  let prio := physicalTapeExtend os x
  let life := (pack z).2
  have hOnly' (A : Offer) (hA : A∈L) : off A=true ↔ A=T ∨ A=U :=
    hOnly A (c4_suffix_catalog_eligible all g A (hPerm.mem_iff.mp hA))
  have hSome : T∈L ∨ U∈L := by
    obtain ⟨A,hA,hI⟩ := hActive
    have hAL := hPerm.mem_iff.mpr hA
    exact ((hOnly' A hAL).mp hI).elim (fun h=>Or.inl (h ▸ hAL)) (fun h=>Or.inr (h ▸ hAL))
  have hNe : prio T≠prio U := by
    by_cases hTL : T∈L
    · by_cases hUL : U∈L
      · let t : OfferType os := ⟨T,List.mem_toFinset.mpr (hPerm.mem_iff.mp hTL)⟩
        let u : OfferType os := ⟨U,List.mem_toFinset.mpr (hPerm.mem_iff.mp hUL)⟩
        change physicalTapeExtend os x t.val≠physicalTapeExtend os x u.val
        rw [physicalTapeExtend_apply,physicalTapeExtend_apply]
        exact fun h=>hTU (congrArg Subtype.val (PriorityClockLaw.injective_of_chamber hr h))
      · have hAbsent : U∉os.toFinset := fun h=>hUL (hPerm.mem_iff.mpr (List.mem_toFinset.mp h))
        have h0 : prio U=0 := by simp [prio,physicalTapeExtend,hAbsent]
        rw [h0]
        exact (hTime T hTL).1.ne'
    · have hUL := hSome.resolve_left hTL
      have hAbsent : T∉os.toFinset := fun h=>hTL (hPerm.mem_iff.mpr (List.mem_toFinset.mp h))
      have h0 : prio T=0 := by simp [prio,physicalTapeExtend,hAbsent]
      rw [h0]
      exact (hTime U hUL).1.ne
  have hFor (t : ℝ) (hm : t∈({1,prio T,prio U}:Finset ℝ)) (ht : 0≤t) (ht' : t≤1)
      (i : Fin J) : untouched g (restoreExterior off L) prio (R.edges i).val t ↔ t<life i := by
    have hTie : t≠life i := by
      have hNamed (A : Offer) (hA : off A=true) : prio A≠life i := by
        by_cases ha : A∈os.toFinset
        · change physicalTapeExtend os (restoreMasterPhysical z) A ≠ life i
          rw [restore_master_named_mark_exact z A hA]
          unfold restoreNamedMark
          rw [dite_eq_left (show A∈os.toFinset ∧ off A=true from ⟨ha,hA⟩)]
          exact hn.1 ⟨⟨A,ha⟩,hA⟩ i
        · have hRaw : prio A=0 := by simp [prio,physicalTapeExtend,ha]
          rw [hRaw]
          exact hn.2.2 i
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact hn.2.1 i
      · exact hNamed T hIT
      · exact hNamed U hIU
    refine (hBits i t ht').trans ?_
    let get : I → ℝ := fun u=>dec z.2 (.inl u)
    let root := restoreRoot (os:=ext) R.edges k i
    have hFuel : k=k₀+1 := hk₀.symm
    have hTimed : (timed get catalog nextCall k root t).2 =
        (timed get catalog nextCall (k₀+1) root t).2 :=
      congrArg (fun fuel : ℕ => (timed get catalog nextCall fuel root t).2) hFuel
    change (timed get catalog nextCall k root t).2=true ↔ t<life i
    rw [hTimed]
    exact restore_rebased_tagged_life_of_bit ban hExt i (R.edges i) k₀
      (fun u=>dec z.2 (.inl u)) t (by linarith) hTie
  have hEval := restore_named_clean_pathwise_score a b c d g L prio hd hS hTime T U hT hU hNe q
    R.edges life hFull hOnly' hForce hFor
  rw [restore_clock_score_on_chamber os _ r x hr,hEval]
  have hTMark : prio T=restoreNamedMark z.1 T := restore_master_named_mark_exact z T hIT
  have hUMark : prio U=restoreNamedMark z.1 U := restore_master_named_mark_exact z U hIU
  rw [hTMark,hUMark]
  have hTM : decide (T∈L)=decide (T∈os) := Bool.decide_congr hPerm.mem_iff
  have hUM : decide (U∈L)=decide (U∈os) := Bool.decide_congr hPerm.mem_iff
  rw [hTM,hUM]

end
end JSP960.TrueFourCycle

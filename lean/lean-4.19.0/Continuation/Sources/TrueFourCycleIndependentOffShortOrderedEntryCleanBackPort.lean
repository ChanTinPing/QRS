module

public import TrueFourCycleIndependentOffShortLocalPortPhysicalCardCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Forward extraction at the same original root and true signed
cell. The resulting port is admitted to the concrete clean local
roster used in the finite negative operator. -/
theorem off_short_ordered_entry_gives_clean_back_port
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ j : CutEdge G,j.val.1≤j.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (W V : DegreeGateWord)
    (hLenW : W.length=k+1+a) (hLenV : V.length=k+1+b) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
    (e.val,(W,V),τ)∈A∪A.map offNativeSwapMarks.toEmbedding →
    ∃ (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
      (D : List (OffNativeTrunkStep G T)),
      let f := offShortActualLocalPivot N d a b G p
      let s := offShortActualLocalStart N d a b G p
      let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
      p.val∈offShortCleanLocalPorts N d a b G ∧ p.val.2.2=τ ∧ D.length=k ∧
      offNativeTrunkChain hw f D e ∧
      (∀ j,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) j) ∧
      P++p.val.2.1.1=W ∧ P++p.val.2.1.2=V := by
  intro T hw A hz
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun j=>j∈G) :=
    Finset.mem_filter.mpr ⟨hComplete e.property,List.mem_toFinset.mp e.property⟩
  obtain ⟨_,_,hAd,hWin,hNN,hZero⟩ :=
    off_short_literal_ordered_union_read N d k B L J G base τ e hSort he _ hz
  have hNe := off_short_actual_zero_table_nondiagnonal N d k G base τ e hSort W V hZero
  obtain ⟨Q,hLen,hQL,hQR⟩ := off_short_native_raw_parts_exist W V k
    ((hAd.2.2 k).mpr (by omega))
  have hQAd : offShortOriginalAdmitted T e.val d k τ Q.leftWord Q.rightWord := by
    simpa only [hQL,hQR] using hAd
  have hLocal := (off_short_exact_pair_admission_iff T e.val d τ Q).mp
    (by simpa only [offShortOriginalAdmitted,hLen] using hQAd)
  obtain ⟨P,f,hP,hRaw,hf⟩ :=
    off_native_actual_forward_decorate G T hw Q.earlier e none hLocal.1
  let D := P.reverse.map OffNativeTrunkStep.flip
  let U := (Q.terminal,Q.leftStart)::Q.left
  let U' := (Q.terminal,Q.rightStart)::Q.right
  have hD : offNativeTrunkChain hw f D e := off_native_trunk_chain_reverse hw P e f hP
  have hDLen : D.length=k := by
    simpa only [D,List.length_map,List.length_reverse,hLen] using congrArg List.length hRaw
  have hU : Q.earlier++U=W := by
    simpa only [OffShortRawParts.leftWord,U,List.append_assoc,List.singleton_append] using hQL
  have hU' : Q.earlier++U'=V := by
    simpa only [OffShortRawParts.rightWord,U',List.append_assoc,List.singleton_append] using hQR
  have hUL : Q.left.length=a := by
    have h := congrArg List.length hU
    simp only [List.length_append,List.length_cons,U,hLen,hLenW] at h
    omega
  have hUR : Q.right.length=b := by
    have h := congrArg List.length hU'
    simp only [List.length_append,List.length_cons,U',hLen,hLenV] at h
    omega
  have hDist : U≠U' := fun h=>hNe (hU.symm.trans ((congrArg (List.append Q.earlier) h).trans hU'))
  have hOK₁ : DegreeGateWordOfferOK T f.val (d-Q.earlier.length) U τ := hf.symm ▸ hLocal.2.2.1
  have hOK₂ : DegreeGateWordOfferOK T f.val (d-Q.earlier.length) U' τ := hf.symm ▸ hLocal.2.2.2.1
  have widen (X : DegreeGateWord) (hX : DegreeGateWordOfferOK T f.val (d-Q.earlier.length) X τ) :
      DegreeGateWordOfferOK T f.val d X τ :=
    ⟨hX.1,hX.2.1.trans_le (Nat.sub_le _ _),hX.2.2⟩
  have hPort := off_short_port_mem_combined_count N d a b G f.val Q.terminal τ Q.leftStart Q.rightStart
    Q.left Q.right
    (Finset.mem_filter.mpr ⟨hComplete f.property,List.mem_toFinset.mp f.property⟩)
    hUL hUR (widen _ hOK₁) (widen _ hOK₂) hDist hLocal.2.2.2.2
  let p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G := ⟨(f.val,(U,U'),τ),hPort⟩
  have hp : offShortActualLocalPivot N d a b G p=f := Subtype.ext rfl
  have hRev : ((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)=Q.earlier := by
    dsimp only [D]
    rw [off_native_trunk_reverse_involution,hRaw]
  have hLocCap : (offNativePairFootprint f.val U U').card≤2+U.length+(U'.length-1) := by
    -- The two selected positive paths have one common initial positive face;
    -- adding each suffix birth contributes at most one label.
    have hp := off_short_local_port_physical_card_cap N d a b G base p
    simpa [p,U,U',hUL,hUR] using hp
  have hAd' : offShortOriginalAdmitted T e.val d D.length τ
      (((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)++U)
      (((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw)++U') := by
    simpa only [hRev,hU,hU',hDLen] using hAd
  obtain ⟨hCard,hClean,hNN'⟩ :=
    (off_short_actual_given_chain_compatibility_iff N d G base τ e f hSort he U U' D
      hD hAd' hDist (by simp [U]) hOK₁.1 hLocCap).mp (by
        simpa only [hRev,hU,hU',hDLen] using And.intro hZero hNN)
  refine ⟨p,D,?_,rfl,hDLen,?_,?_,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨hPort,by simpa [p,U,U',List.length_cons,hUL,hUR,offShortTrueNonnested,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using And.intro hCard hNN'⟩
  · simpa only [hp] using hD
  · exact hClean
  · rw [hRev]; exact hU
  · rw [hRev]; exact hU'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

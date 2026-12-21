module

public import RemovalTerminalLawEarlyTrackingBFLRoleSidePinnedChart
public import RemovalTerminalLawEarlyTrackingBFLRoleLadderScale
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

/-- The proxy and the actual forward test set multiply to the exact
whole-copy scale. In particular no root-only edge is paid a second time. -/
theorem bflRole_side_scale_factor (P U : LadderState) (hP : LadderGood P)
    (I : Finset ℕ) (σ : ℕ→ℕ) (G : BFLSideRoleGeometry P U I σ) (N p : ℝ) :
    bflTemplateScale N p P*
      (N^(U.last-P.last)*p^(forwardCoreTests U I).card)=bflTemplateScale N p U := by
  classical
  let R := U.edges.filter (fun e => e.1∈I ∧ e.2∈I)
  let F := forwardCoreTests U I
  have hi : I⊆Finset.range (U.last+1) := by
    intro i hi
    rw [←G.rootImage] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (G.bound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  have hIC : I.card=P.last+1 := by
    rw [←G.rootImage,Finset.card_image_iff.mpr G.injective,Finset.card_range]
  have hLU : P.last≤U.last := by
    have H := Finset.card_le_card hi
    rw [hIC,Finset.card_range] at H
    omega
  have hRI : R.card=P.edges.card := by
    rw [show R=U.edges.filter (fun e => e.1∈I ∧ e.2∈I) by rfl,←G.edges]
    apply Finset.card_image_iff.mpr
    intro e he f hf hEq
    have he' := hP.2.1 e (show e∈P.edges from he)
    have hf' := hP.2.1 f (show f∈P.edges from hf)
    apply Prod.ext
    · exact G.injective
        (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (congrArg Prod.fst hEq)
    · exact G.injective
        (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (congrArg Prod.snd hEq)
  have hDJ : Disjoint R F := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp he).2
  have hUnion : R∪F=U.edges := Finset.filter_union_filter_not_eq _ _
  have hEC : P.edges.card+F.card=U.edges.card := by
    rw [←hUnion,Finset.card_union_of_disjoint hDJ,hRI]
  have hLC : P.last-1+(U.last-P.last)=U.last-1 := by have := hP.1; omega
  unfold bflTemplateScale
  change N^(P.last-1)*p^P.edges.card*(N^(U.last-P.last)*p^F.card)=_
  rw [←hLC,←hEC,pow_add,pow_add]
  ring

set_option maxHeartbeats 1500000 in
/-- The scale returned by the actual side-core concentration theorem
equals the forward factor in the signed role, including the entire
remaining chronological suffix. -/
theorem bflRole_side_probability_scale_matched {j : ℕ}
    (F : ForwardSideFan j) (I : Finset ℕ) (hI : F.RootCompatible I)
    (P s t : LadderState) (hP : LadderGood P) (hs : LadderGood s) (σ : ℕ→ℕ)
    (G : BFLSideRoleGeometry P t I σ)
    (w : List LadderLetter) (hr : ladderRun s w=some t)
    (hC : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hE : forwardCoreTests s I=F.edges) (N p : ℝ) :
    bflTemplateScale N p P*
      (N^(j+1+w.length)*p^(F.edges.card+(w.map LadderLetter.edgeCount).sum))=
      bflTemplateScale N p t := by
  classical
  let L := (Finset.univ : Finset (Fin (j+1))).image F.label
  have hDJ : Disjoint I L := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hI.2.2.2 i hu
  have hIC : I.card=P.last+1 := by
    rw [←G.rootImage,Finset.card_image_iff.mpr G.injective,Finset.card_range]
  have hLC : L.card=j+1 := by
    unfold L
    rw [Finset.card_image_of_injective _ F.label.injective]
    simp
  have hSum : P.last+1+(j+1)=s.last+1 := by
    change I∪L=Finset.range (s.last+1) at hC
    have H : (I∪L).card=s.last+1 := by rw [hC,Finset.card_range]
    rwa [Finset.card_union_of_disjoint hDJ,hIC,hLC] at H
  have hSub : ∀ i∈I,i≤s.last := by
    intro i hi
    have H : i∈Finset.range (s.last+1) := by rw [←hC]; exact Finset.mem_union_left _ hi
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp H)
  have hRun := rootFilteredLadder_run I s t w hSub hs hr
  have hEdge := (ladderRun_good_count _ _ _ (rootFilteredLadder_good I s hs) hRun).2.2
  change (forwardCoreTests t I).card=(forwardCoreTests s I).card+(w.map LadderLetter.edgeCount).sum at hEdge
  rw [hE] at hEdge
  have hLast := (ladderRun_good_count _ _ _ hs hr).2.1
  have hFree : t.last-P.last=j+1+w.length := by omega
  rw [←hFree,←hEdge]
  exact bflRole_side_scale_factor P t hP I σ G N p

end JSP960.RemovalTerminalLaw

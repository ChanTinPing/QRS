module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryActualRoster
public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraActualRoster
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPrefix
@[expose] public section

/-! Source only. Exhaust the native, nonnested formal-disjoint minimum
by the two owner rosters on the same canonical marked tape. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_minimal_literal_attachment_cases
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hTop : degreeGateUniqueBirthTop C) (hTri : degreeGateTrianglesAreBirths C)
    (hRoot : C.φ 0≠C.φ 1) (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let A := degreeGateAncestralBirths C hs (degreeGateBirthParent m) (C.live m hm).1
    let B := degreeGateAncestralBirths C hs (degreeGateBirthParent n) (C.live n hn).1
    let X := A.toFinset∪B.toFinset
    let O := ∃ q,OffNativeLiteralFirstRepeat C X q ∧ OffNativeLiteralOrdinarySpoke C X q
    let E := ∃ q,OffNativeLiteralFirstRepeat C X q ∧ OffNativeLiteralTwoExtra C X q
    ¬Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) →
      (O ∨ E) ∧ ¬(O ∧ E) := by
  intro A B X O E hRepeat
  obtain ⟨q,hq,i,hi,j,hj,hAge,hInj,hOld,_⟩ :=
    degree_gate_first_repeat_exact_paid_prefix C hs hTop hTri hRoot m n hm hn hDistinct hType hRepeat
  have hAgeEq : degreeGatePriorBirths X q.c=(A.take i).toFinset∪(B.take j).toFinset := hAge
  have hFirst : OffNativeLiteralFirstRepeat C X q := by
    refine ⟨hq,?_,?_⟩
    · simpa only [offNativeEarlierVertices,hAgeEq] using hInj
    · simpa only [offNativeEarlierVertices,hAgeEq] using hOld
  have hOpp (p : Offer) :
      OffNativeLiteralTwoExtra C X p ↔ ¬OffNativeLiteralOrdinarySpoke C X p := by
    simp only [OffNativeLiteralOrdinarySpoke,OffNativeLiteralTwoExtra,not_or]
  constructor
  · by_cases h : OffNativeLiteralOrdinarySpoke C X q
    · exact Or.inl ⟨q,hFirst,h⟩
    · exact Or.inr ⟨q,hFirst,(hOpp q).mpr h⟩
  · intro hBoth
    obtain ⟨⟨p,hp,hOrd⟩,⟨s,ht,hExtra⟩⟩ := hBoth
    have hGeo := degree_gate_two_mark_positive_ancestry C hs m n hm hn
    have hEq : p=s := off_native_literal_first_repeat_unique C X hGeo.1 hGeo.2.1 hTop p s hp ht
    exact ((hOpp s).mp hExtra) (hEq ▸ hOrd)

private def offNativeMinimalCanonicalCover (N d : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : DegreeGateCoverChart :=
  degreeGateLayers (liveProposals (physicalCompleteOffers N) G)
    (degreeGateCoverStart z.1.1 z.1.2 base) d

private theorem off_native_minimal_canonical_tree (N d : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) :
    DegreeGateTreeChart (offNativeMinimalCanonicalCover N d G base z) :=
  degree_gate_tree_layers _ _ (degree_gate_tree_start z.1.1 z.1.2 base) d

private def offNativeMinimalCanonicalBirths (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) : Finset Offer :=
  let C := offNativeMinimalCanonicalCover N d G base z.val
  let hs := off_native_minimal_canonical_tree N d G base z.val
  let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
  (degreeGateAncestralBirths C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1).toFinset ∪
    (degreeGateAncestralBirths C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1).toFinset

def offNativeMinimalDisjointPred (equal : Bool) (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) : Prop :=
  let C := offNativeMinimalCanonicalCover N d G base z.val
  let hs := off_native_minimal_canonical_tree N d G base z.val
  let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  offShortTrueNonnested z.val.2.2 z.val.2.1.1 z.val.2.1.2 ∧
    (¬∃ x,x∈offExposeEndpoints (degreeGateBirthParent J.t) ∧
         x∈offExposeEndpoints (degreeGateBirthParent J.u)) ∧
    (if equal then degreeGateWordEnd z.val.1 z.val.2.1.1=degreeGateWordEnd z.val.1 z.val.2.1.2
      else degreeGateWordEnd z.val.1 z.val.2.1.1≠degreeGateWordEnd z.val.1 z.val.2.1.2) ∧
    U.card-(U.image C.φ).card=offNativeMinimalRepeatQuota equal

def offNativeMinimalDisjointRoster (equal : Bool) (N d l r k : ℕ) (G : Graph) (base : Offer) :
    Finset DegreeGateHostMarkedObject :=
  ((degreeGateNativeMarkedSector N d l r k G).attach.filter
    (offNativeMinimalDisjointPred equal N d l r k G base)).map ⟨Subtype.val,Subtype.val_injective⟩

private def offNativeMinimalDisjointWitness (isExtra : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) : Prop :=
  let C := offNativeMinimalCanonicalCover N d G base z.val
  let X := offNativeMinimalCanonicalBirths N d l r k G base z
  ∃ q,OffNativeLiteralFirstRepeat C X q ∧
    if isExtra then OffNativeLiteralTwoExtra C X q else OffNativeLiteralOrdinarySpoke C X q

private theorem off_native_minimal_disjoint_mem_branch (isExtra equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) :
    z.val∈(if isExtra then offNativeMinimalTwoExtraActualRoster equal N d l r k G base
      else offNativeMinimalOrdinaryActualRoster equal N d l r k G base) ↔
    offNativeMinimalDisjointPred equal N d l r k G base z ∧
      offNativeMinimalDisjointWitness isExtra N d l r k G base z := by
  cases isExtra
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, offNativeMinimalOrdinaryActualRoster,
      offNativeMinimalTwoExtraActualRoster]
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
      have hu' : u=z := Subtype.ext he
      subst u
      obtain ⟨h1,h2,h3,h4,hw⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨⟨h1,h2,h3,h4⟩,hw⟩
    · rintro ⟨⟨h1,h2,h3,h4⟩,hw⟩
      exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h1,h2,h3,h4,hw⟩,rfl⟩

private theorem off_native_minimal_disjoint_canonical_witness_cases (equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) (z : {z // z∈degreeGateNativeMarkedSector N d l r k G})
    (hz : offNativeMinimalDisjointPred equal N d l r k G base z) :
    let O := offNativeMinimalDisjointWitness false N d l r k G base z
    let E := offNativeMinimalDisjointWitness true N d l r k G base z
    (O ∨ E) ∧ ¬(O ∧ E) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := offNativeMinimalCanonicalCover N d G base z.val
  let hs := off_native_minimal_canonical_tree N d G base z.val
  let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
  let X := offNativeMinimalCanonicalBirths N d l r k G base z
  let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp z.property
  obtain ⟨⟨m,n⟩,hmn,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hType,_,_,_⟩ := Finset.mem_filter.mp hmn
  have hRootE : e=z.val.1 := congrArg Prod.fst hObj
  have hRawL : m.1=z.val.2.1.1 := congrArg (fun t : DegreeGateHostMarkedObject=>t.2.1.1) hObj
  have hRawR : n.1=z.val.2.1.2 := congrArg (fun t : DegreeGateHostMarkedObject=>t.2.1.2) hObj
  have hN := physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
  rw [hRootE] at hN
  have hφ0 : C.φ 0=z.val.1.1 :=
    (degree_gate_layers_extends (degreeGateCoverStart z.val.1.1 z.val.1.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
  have hφ1 : C.φ 1=z.val.1.2 :=
    (degree_gate_layers_extends (degreeGateCoverStart z.val.1.1 z.val.1.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1 =
      z.val.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1 =
      z.val.2.1.2 := congrArg Prod.fst J.addrRight
  have hτL : C.physical J.t=z.val.2.2 := congrArg Prod.snd J.addrLeft
  have hτR : C.physical J.u=z.val.2.2 := congrArg Prod.snd J.addrRight
  have hDistinct : J.t≠J.u := by
    intro h
    have hSame (a b : Offer) (ha : a∈C.roster) (hb : b∈C.roster) (hab : a=b) :
        degreeGateOfferAddress C hs a ha = degreeGateOfferAddress C hs b hb := by
      subst b
      rfl
    have hAddr := congrArg Prod.fst (hSame _ _ J.ht J.hu h)
    exact hNe (Prod.ext (hRawL.trans (hW.symm.trans (hAddr.trans (hV.trans hRawR.symm)))) hType)
  have hDef : U.card-(U.image C.φ).card=offNativeMinimalRepeatQuota equal := hz.2.2.2
  have hInj : ¬Set.InjOn C.φ ↑U := by
    intro hh
    have hEq := Finset.card_image_of_injOn hh
    have hPos : 0<offNativeMinimalRepeatQuota equal := by cases equal <;> decide
    omega
  exact off_native_minimal_literal_attachment_cases C hs
    (degree_gate_unique_top_layers T z.val.1.1 z.val.1.2 base d)
    (degree_gate_triangles_layers T _ (degree_gate_triangles_start _ _ _) d)
    (by rw [hφ0,hφ1]; exact hN.1.ne)
    J.t J.u J.ht J.hu hDistinct (hτL.trans hτR.symm) hInj

/-- The witness tests exhaust exactly the native minimum and the two
sources select disjoint sets, even though their witnesses are existential. -/
theorem off_native_minimal_disjoint_roster_partition (equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) :
    let O := offNativeMinimalOrdinaryActualRoster equal N d l r k G base
    let E := offNativeMinimalTwoExtraActualRoster equal N d l r k G base
    Disjoint O E ∧ O∪E=offNativeMinimalDisjointRoster equal N d l r k G base := by
  intro O E
  have hDis : Disjoint O E := by
    refine Finset.disjoint_left.mpr ?_
    intro z hO hE
    let w : {x // x∈degreeGateNativeMarkedSector N d l r k G} :=
      ⟨z,off_native_minimal_ordinary_actual_roster_subset equal N d l r k G base hO⟩
    have h1 := (off_native_minimal_disjoint_mem_branch false equal N d l r k G base w).mp hO
    have h2 := (off_native_minimal_disjoint_mem_branch true equal N d l r k G base w).mp hE
    exact (off_native_minimal_disjoint_canonical_witness_cases equal N d l r k G base w h1.1).2
      ⟨h1.2,h2.2⟩
  refine ⟨hDis,?_⟩
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with ho|he
    · let w : {x // x∈degreeGateNativeMarkedSector N d l r k G} :=
        ⟨z,off_native_minimal_ordinary_actual_roster_subset equal N d l r k G base ho⟩
      have hw := (off_native_minimal_disjoint_mem_branch false equal N d l r k G base w).mp ho
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hw.1⟩,rfl⟩
    · let w : {x // x∈degreeGateNativeMarkedSector N d l r k G} :=
        ⟨z,off_native_minimal_two_extra_actual_roster_subset equal N d l r k G base he⟩
      have hw := (off_native_minimal_disjoint_mem_branch true equal N d l r k G base w).mp he
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hw.1⟩,rfl⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    have hp := (Finset.mem_filter.mp hw).2
    rcases (off_native_minimal_disjoint_canonical_witness_cases equal N d l r k G base w hp).1 with ho|he
    · exact Finset.mem_union.mpr (Or.inl ((off_native_minimal_disjoint_mem_branch
        false equal N d l r k G base w).mpr ⟨hp,ho⟩))
    · exact Finset.mem_union.mpr (Or.inr ((off_native_minimal_disjoint_mem_branch
        true equal N d l r k G base w).mpr ⟨hp,he⟩))

/-- A native atom carries its actual word lengths and common count.
These coordinates come from the primitive sector membership, before
testing any of the minimum-disjoint witnesses. -/
theorem off_native_minimal_disjoint_atom_coordinates (equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : z∈offNativeMinimalDisjointRoster equal N d l r k G base) :
    z.2.1.1.length=l ∧ z.2.1.2.length=r ∧
      ∀ j,DegreeGateSharedIndex z.2.1.1 z.2.1.2 j↔j<k := by
  obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hz
  change w.val=z at hw
  subst z
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp w.property
  obtain ⟨⟨m,n⟩,hmn,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,_,_,hL,hR,hCut⟩ := Finset.mem_filter.mp hmn
  have hW : m.1=w.val.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hV : n.1=w.val.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  rw [←hW,←hV]
  exact ⟨hL,hR,hCut⟩

/-- The merged count and both ordered arm lengths identify at most
one cell. There is no multiplicity from the length reindexing. -/
theorem off_native_minimal_disjoint_layout_coordinates_unique (equal : Bool) (N d : ℕ)
    (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject) (u k a U K A : ℕ)
    (hk : k≤u) (ha : a≤u-k) (hK : K≤U) (hA : A≤U-K)
    (hz : z∈offNativeMinimalDisjointRoster equal N d (k+a) (k+(u-k-a)) k G base)
    (hZ : z∈offNativeMinimalDisjointRoster equal N d (K+A) (K+(U-K-A)) K G base) :
    u=U ∧ k=K ∧ a=A := by
  obtain ⟨hL,hR,hCommon⟩ := off_native_minimal_disjoint_atom_coordinates equal N d _ _ k G base z hz
  obtain ⟨hL',hR',hCommon'⟩ := off_native_minimal_disjoint_atom_coordinates equal N d _ _ K G base z hZ
  have hkk : k=K := by
    rcases lt_trichotomy k K with h|h|h
    · exact False.elim ((Nat.lt_irrefl k) ((hCommon k).mp ((hCommon' k).mpr h)))
    · exact h
    · exact False.elim ((Nat.lt_irrefl K) ((hCommon' K).mp ((hCommon K).mpr h)))
  exact ⟨by omega,hkk,by omega⟩

/-- Restrict to any literal bank, in particular the native
one-orientation bank. The split exacts its original coefficient on
each retained atom. -/
theorem off_native_minimal_disjoint_restricted_sum (equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) (R : Finset DegreeGateHostMarkedObject)
    (f : DegreeGateHostMarkedObject→ℝ) :
    let O := offNativeMinimalOrdinaryActualRoster equal N d l r k G base
    let E := offNativeMinimalTwoExtraActualRoster equal N d l r k G base
    let M := offNativeMinimalDisjointRoster equal N d l r k G base
    (∑ z∈M∩R,f z)=(∑ z∈O∩R,f z)+(∑ z∈E∩R,f z) := by
  intro O E M
  obtain ⟨hDis,hEq⟩ := off_native_minimal_disjoint_roster_partition equal N d l r k G base
  have hUnion : (O∩R)∪(E∩R)=M∩R := by
    ext z
    have h : z∈O∨z∈E ↔ z∈M := by
      change O∪E=M at hEq
      rw [←Finset.mem_union,hEq]
    simp only [Finset.mem_union,Finset.mem_inter]
    rw [←h]
    constructor
    · rintro (⟨hz,hr⟩|⟨hz,hr⟩)
      · exact ⟨Or.inl hz,hr⟩
      · exact ⟨Or.inr hz,hr⟩
    · rintro ⟨hz|hz,hr⟩
      · exact Or.inl ⟨hz,hr⟩
      · exact Or.inr ⟨hz,hr⟩
  have hSep : Disjoint (O∩R) (E∩R) := by
    refine Finset.disjoint_left.mpr ?_
    intro z ho he
    exact (Finset.disjoint_left.mp hDis) (Finset.mem_inter.mp ho).1 (Finset.mem_inter.mp he).1
  rw [←hUnion,Finset.sum_union hSep]

#print axioms off_native_minimal_disjoint_roster_partition
#print axioms off_native_minimal_disjoint_layout_coordinates_unique
#print axioms off_native_minimal_disjoint_restricted_sum
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

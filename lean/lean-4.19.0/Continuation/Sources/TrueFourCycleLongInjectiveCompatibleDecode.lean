module

public import TrueFourCycleLongInjectiveActualPortInverse
public import TrueFourCycleLongInjectiveActualSigma
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

structure LongInjectiveLocalGeometry where
  birth : Offer
  anchor : ℕ
  leftStart : ℕ
  rightStart : ℕ
  leftLabels : List ℕ
  rightLabels : List ℕ

def longInjectiveLocalDecodes (a b : ℕ) (z : DegreeGateHostMarkedObject)
    (P : LongInjectiveLocalGeometry) : Prop :=
  ∃ A B : DegreeGateWord,
    z.2.1.1=(P.birth,edge P.anchor P.leftStart)::A ∧
    z.2.1.2=(P.birth,edge P.anchor P.rightStart)::B ∧
    P.anchor∈faceVerts P.birth ∧ P.leftStart∈faceVerts P.birth ∧ P.rightStart∈faceVerts P.birth ∧
    P.leftLabels.length=a ∧ P.rightLabels.length=b ∧
    longInjectiveProtectedArms (faceVerts P.birth) P.leftLabels P.rightLabels ∧
    longInjectiveArmRead P.anchor P.leftStart P.leftLabels A ∧
    longInjectiveArmRead P.anchor P.rightStart P.rightLabels B ∧
    faceVerts z.2.2={P.anchor,longInjectiveArmEnd P.leftStart P.leftLabels,
      longInjectiveArmEnd P.rightStart P.rightLabels}

theorem longInjective_actual_local_decode_unique
    (N d a b : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortCleanLocalPorts N d a b G) (hLong : 2≤a+b) :
    ∃! P : LongInjectiveLocalGeometry,longInjectiveLocalDecodes a b z P := by
  obtain ⟨t,u,x,y,as,bs,A,B,hL,hR,hu,hx,hy,ha,hb,hOld,hReadL,hReadR,hSeam⟩ :=
    longInjective_actual_clean_port_inverse N d a b G z hz hLong
  refine ⟨⟨t,u,x,y,as,bs⟩,⟨A,B,hL,hR,hu,hx,hy,ha,hb,hOld,hReadL,hReadR,hSeam⟩,?_⟩
  rintro ⟨t',u',x',y',as',bs'⟩
    ⟨A',B',hL',hR',_,_,_,_,_,_,hReadL',hReadR',hSeam'⟩
  obtain ⟨hFirst,hTail⟩ := List.cons.inj (hL.symm.trans hL')
  obtain ⟨hFirstR,hTailR⟩ := List.cons.inj (hR.symm.trans hR')
  have hT : t=t' := congrArg Prod.fst hFirst
  subst t'
  subst A'
  subst B'
  have hEdgeL : edge u x=edge u' x' := congrArg Prod.snd hFirst
  have hEdgeR : edge u y=edge u' y' := congrArg Prod.snd hFirstR
  let T := liveProposals (physicalCompleteOffers N) G
  have hMem := (mem_filter.mp hz).1
  obtain ⟨hRawL,hRawR,_,_,_⟩ := longInjective_native_sector_unpack N d _ _ _ G z hMem
  have hGoodL := (degree_gate_direct_roster_spec T d _ _ _ _).mp hRawL
  have hGoodR := (degree_gate_direct_roster_spec T d _ _ _ _).mp hRawR
  rw [hL] at hGoodL
  rw [hR] at hGoodR
  have hEndL : degreeGateWordEnd (edge u x) A∈z.2.2.edges := by
    rw [←show degreeGateWordEnd z.1 ((t,edge u x)::A)=degreeGateWordEnd (edge u x) A from
      degree_gate_word_end_append z.1 [(t,edge u x)] A]
    exact hGoodL.2.2.2.2
  have hEndR : degreeGateWordEnd (edge u y) B∈z.2.2.edges := by
    rw [←show degreeGateWordEnd z.1 ((t,edge u y)::B)=degreeGateWordEnd (edge u y) B from
      degree_gate_word_end_append z.1 [(t,edge u y)] B]
    exact hGoodR.2.2.2.2
  have hEndNe : longInjectiveArmEnd x as≠longInjectiveArmEnd y bs := by
    intro H
    rw [H] at hSeam
    have hF := faceVerts_card z.2.2
    rw [hSeam] at hF
    have hCard := Finset.card_insert_le u ({longInjectiveArmEnd y bs}:Finset ℕ)
    simp only [Finset.pair_eq_singleton] at hF
    simp only [Finset.card_singleton] at hCard
    omega
  have hEL := longInjective_arm_cursor u x as A hReadL
  have hER := longInjective_arm_cursor u y bs B hReadR
  have hNe : degreeGateWordEnd (edge u x) A≠degreeGateWordEnd (edge u y) B := by
    rw [hEL,hER]
    exact fun h=>hEndNe (longInjective_same_anchor_edge_injective u h)
  obtain ⟨w,_,hUnique⟩ :=
    longInjective_two_offer_edges_unique_anchor z.2.2 _ _ hEndL hEndR hNe
  have huW : u=w := hUnique u
    ⟨hEL.symm ▸ (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inl rfl),
      hER.symm ▸ (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inl rfl)⟩
  have hEL' := longInjective_arm_cursor u' x' as' A hReadL'
  have hER' := longInjective_arm_cursor u' y' bs' B hReadR'
  rw [←hEdgeL] at hEL'
  rw [←hEdgeR] at hER'
  have huW' : u'=w := hUnique u'
    ⟨hEL'.symm ▸ (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inl rfl),
      hER'.symm ▸ (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inl rfl)⟩
  have huEq : u'=u := huW'.trans huW.symm
  clear huW'
  subst u'
  have hxEq := longInjective_same_anchor_edge_injective u hEdgeL
  have hyEq := longInjective_same_anchor_edge_injective u hEdgeR
  subst x'
  subst y'
  have haEq := longInjective_arm_vertices_injective u x A as as' hReadL hReadL'
  have hbEq := longInjective_arm_vertices_injective u y B bs bs' hReadR hReadR'
  subst as'
  subst bs'
  rfl

/-- The compatible sigma at a fixed literal reverse trunk. Its predicate
is the original no-bad-label test, not a newly assumed graph law. -/
def LongInjectiveFixedTrunkFibre
    (N d a b k : ℕ) (G : Graph) (τ : Offer) (e : CutEdge G)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))) :=
  {p : OffShortNativeCompatibleSigma N d a b k G τ e // p.2.val=D}

/-- Encode the sigma by its physical pivot and ordered anchored path
geometry. The inverse preserves the literal type, rooted words, and
fixed trunk, so any coefficient retains its multiplicity. -/
def longInjective_compatible_geometry_equiv
    (N d a b k : ℕ) (G : Graph) (τ : Offer) (e : CutEdge G)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G)))
    (hLong : 2≤a+b) :
    LongInjectiveFixedTrunkFibre N d a b k G τ e D ≃
      {C : Edge×LongInjectiveLocalGeometry //
        ∃ F : LongInjectiveFixedTrunkFibre N d a b k G τ e D,
          F.val.1.val.val.1=C.1 ∧ longInjectiveLocalDecodes a b F.val.1.val.val C.2} := by
  let X := LongInjectiveFixedTrunkFibre N d a b k G τ e D
  let Y := {C : Edge×LongInjectiveLocalGeometry //
      ∃ F : X,F.val.1.val.val.1=C.1 ∧ longInjectiveLocalDecodes a b F.val.1.val.val C.2}
  have total (F : X) :
      ∃! C : LongInjectiveLocalGeometry,longInjectiveLocalDecodes a b F.val.1.val.val C :=
    longInjective_actual_local_decode_unique N d a b G _ F.val.1.property.1 hLong
  let f (F : X) := Classical.choose (total F).exists
  have hf (F : X) := Classical.choose_spec (total F).exists
  let g (C : Y) := Classical.choose C.property
  have hg (C : Y) := Classical.choose_spec C.property
  have uniq (F F' : X) (C : LongInjectiveLocalGeometry)
      (he : F.val.1.val.val.1=F'.val.1.val.val.1)
      (hD : longInjectiveLocalDecodes a b F.val.1.val.val C)
      (hD' : longInjectiveLocalDecodes a b F'.val.1.val.val C) : F=F' := by
    obtain ⟨A,B,hL,hR,_,_,_,_,_,_,hA,hB,_⟩ := hD
    obtain ⟨A',B',hL',hR',_,_,_,_,_,_,hA',hB',_⟩ := hD'
    have hAe := longInjective_arm_read_injective _ _ _ A A' hA hA'
    have hBe := longInjective_arm_read_injective _ _ _ B B' hB hB'
    have ht : F.val.1.val.val.2.2=F'.val.1.val.val.2.2 :=
      F.val.1.property.2.trans F'.val.1.property.2.symm
    have hp : F.val.1.val.val=F'.val.1.val.val := Prod.ext he (Prod.ext
      (Prod.ext (hL.trans (hAe ▸ hL'.symm)) (hR.trans (hBe ▸ hR'.symm))) ht)
    have hp' : F.val.1=F'.val.1 := Subtype.ext (Subtype.ext hp)
    apply Subtype.ext
    apply Sigma.ext hp'
    rcases F with ⟨⟨p,W⟩,hW⟩
    rcases F' with ⟨⟨p',W'⟩,hW'⟩
    dsimp only at hp' hW hW' ⊢
    subst p'
    exact heq_of_eq (Subtype.ext (hW.trans hW'.symm))
  refine
    { toFun := fun F=>⟨(F.val.1.val.val.1,f F),⟨F,rfl,hf F⟩⟩
      invFun := g
      left_inv := ?_
      right_inv := ?_ }
  · intro F
    let C : Y := ⟨(F.val.1.val.val.1,f F),⟨F,rfl,hf F⟩⟩
    change g C=F
    exact uniq (g C) F C.val.2 (hg C).1 (hg C).2 (hf F)
  · intro C
    apply Subtype.ext
    refine Prod.ext (hg C).1 ?_
    obtain ⟨c,hc,hUn⟩ := total (g C)
    exact (hUn (f (g C)) (hf _)).trans (hUn C.val.2 (hg C).2).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

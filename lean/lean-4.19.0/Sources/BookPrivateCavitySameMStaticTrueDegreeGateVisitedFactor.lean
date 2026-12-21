module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpinePathMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory
open scoped Classical BigOperators
noncomputable section

def degreeGatePositiveSelected (U : Finset DegreeGateWordOffer) (m n : DegreeGateWordOffer) :
    Finset DegreeGateWordOffer :=
  U.filter (fun a=>DegreeGateStrictCone a m.1 ∨ DegreeGateStrictCone a n.1)

def degreeGateChildWords (e : Edge) (a : DegreeGateWordOffer) : Finset DegreeGateWord :=
  (degreeGateFirstChildren (degreeGateWordEnd e a.1) a.2).image (fun y=>a.1++[(a.2,y)])

def degreeGateVisitWords (U : Finset DegreeGateWordOffer) (e : Edge)
    (m n : DegreeGateWordOffer) : Finset DegreeGateWord :=
  insert [] ((degreeGatePositiveSelected U m n).biUnion (degreeGateChildWords e))

theorem degree_gate_visits_decompose (T : Finset Offer) (e : Edge) (p : Option Offer) (M V : DegreeGateWord)
    (hM : degreeGateAllowedWord T e p M) :
    DegreeGateSpineVisits e M V ↔ V=[] ∨ ∃ a : DegreeGateWordOffer,
      DegreeGateStrictCone a M ∧ V∈degreeGateChildWords e a := by
  induction M generalizing e p V with
  | nil =>
    change V=[] ↔ _
    constructor
    · exact Or.inl
    · rintro (h|⟨a,⟨r,W,h⟩,_⟩)
      · exact h
      · have hN := congrArg List.length h
        simp at hN
  | cons z M ih =>
    obtain ⟨t,r⟩ := z
    obtain ⟨_,_,_,hR,hne,hChild⟩ := hM
    have hr : r∈degreeGateFirstChildren e t := mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hR⟩
    constructor
    · rintro (h|⟨y,hy,h⟩|⟨L,h,hL⟩)
      · exact Or.inl h
      · exact Or.inr ⟨([],t),⟨r,List.prefix_append [(t,r)] M⟩,mem_image.mpr ⟨y,hy,h.symm⟩⟩
      · subst V
        rcases (ih r (some t) L hChild).mp hL with h|⟨a,⟨y,W,hW⟩,ha⟩
        · subst L
          exact Or.inr ⟨([],t),⟨r,List.prefix_append [(t,r)] M⟩,mem_image.mpr ⟨r,hr,rfl⟩⟩
        · obtain ⟨w,hw,hwL⟩ := mem_image.mp ha
          refine Or.inr ⟨((t,r)::a.1,a.2),⟨y,W,congrArg (List.cons (t,r)) hW⟩,?_⟩
          have hEnd : degreeGateWordEnd e ((t,r)::a.1)=degreeGateWordEnd r a.1 :=
            degree_gate_word_end_append e [(t,r)] a.1
          apply mem_image.mpr
          exact ⟨w,hEnd.symm ▸ hw,congrArg (List.cons (t,r)) hwL⟩
    · rintro (h|⟨a,⟨y,W,hW⟩,ha⟩)
      · exact Or.inl h
      obtain ⟨w,hw,hV⟩ := mem_image.mp ha
      obtain ⟨A,u⟩ := a
      cases A with
      | nil =>
        change (u,y)::W=(t,r)::M at hW
        have hE := congrArg Prod.fst (List.cons.inj hW).1
        change u=t at hE
        subst u
        exact Or.inr (Or.inl ⟨w,hw,hV.symm⟩)
      | cons a A =>
        change a::((A++[(u,y)])++W)=(t,r)::M at hW
        obtain ⟨hA,hW⟩ := List.cons.inj hW
        subst a
        change (t,r)::(A++[(u,w)])=V at hV
        subst V
        have hEnd : degreeGateWordEnd e ((t,r)::A)=degreeGateWordEnd r A :=
          degree_gate_word_end_append e [(t,r)] A
        exact Or.inr (Or.inr ⟨A++[(u,w)],rfl,(ih r (some t) _ hChild).mpr
          (Or.inr ⟨(A,u),⟨y,W,(List.cons.inj hW).2⟩,mem_image.mpr ⟨w,hEnd ▸ hw,rfl⟩⟩)⟩)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

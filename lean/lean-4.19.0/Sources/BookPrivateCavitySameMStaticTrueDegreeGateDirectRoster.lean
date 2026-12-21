module

public import BookPrivateCavitySameMStaticTrueDegreeGateBranchWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateFirstOffers (T : Finset Offer) (e : Edge) (p : Option Offer) : Finset Offer :=
  T.filter fun t=>some t≠p ∧ e∈t.edges

def degreeGateFirstChildren (e : Edge) (τ : Offer) : Finset Edge := τ.edges.toFinset.erase e

def degreeGateWordPrepend (z : Offer×Edge) (t : DegreeGateWord×Offer) : DegreeGateWord×Offer :=
  (z::t.1,t.2)

def degreeGateDirectRoster (T : Finset Offer) : ℕ→Edge→Option Offer→Finset (DegreeGateWord×Offer)
  | 0,_,_ => ∅
  | d+1,e,p =>
    (degreeGateFirstOffers T e p).biUnion fun t=>
      insert ([],t) ((degreeGateFirstChildren e t).biUnion fun q=>
        (degreeGateDirectRoster T d q (some t)).image (degreeGateWordPrepend (t,q)))

def DegreeGatePrivateWordOfferOK (T : Finset Offer) (e : Edge) (p : Option Offer)
    (d : ℕ) (w : DegreeGateWord) (τ : Offer) : Prop :=
  degreeGateAllowedWord T e p w ∧ w.length<d ∧ τ∈T ∧
    some τ≠degreeGateWordLast p w ∧ degreeGateWordEnd e w∈τ.edges

theorem degree_gate_direct_roster_spec (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (w : DegreeGateWord) (τ : Offer) :
    (w,τ)∈degreeGateDirectRoster T d e p ↔ DegreeGatePrivateWordOfferOK T e p d w τ := by
  induction d generalizing e p w τ with
  | zero => simp [degreeGateDirectRoster,DegreeGatePrivateWordOfferOK]
  | succ d ih =>
    cases w with
    | nil =>
      simp only [degreeGateDirectRoster,DegreeGatePrivateWordOfferOK,mem_biUnion,mem_insert,mem_image,
        List.length_nil,Nat.zero_lt_succ,degreeGateWordLast,List.getLast?_nil,degreeGateWordEnd,
        Option.map_none,Option.getD_none]
      constructor
      · rintro ⟨q,hq,hEq|⟨q',_,z,_,hh⟩⟩
        · have heq : τ=q := congrArg Prod.snd hEq
          subst q
          have H := mem_filter.mp hq
          exact ⟨trivial,True.intro,H.1,H.2.1,H.2.2⟩
        · exact False.elim (by simpa [degreeGateWordPrepend] using congrArg Prod.fst hh)
      · rintro ⟨_,_,hτ,hτp,hInc⟩
        exact ⟨τ,mem_filter.mpr ⟨hτ,hτp,hInc⟩,Or.inl rfl⟩
    | cons z w =>
      obtain ⟨t,r⟩ := z
      have hTail (q : Offer) (x : Edge) :
          DegreeGatePrivateWordOfferOK T x (some q) d w τ ↔
          degreeGateAllowedWord T x (some q) w ∧ w.length<d ∧ τ∈T ∧
          some τ≠degreeGateWordLast (some q) w ∧ degreeGateWordEnd x w∈τ.edges := Iff.rfl
      have hEnd : degreeGateWordEnd e ((t,r)::w)=degreeGateWordEnd r w := by
        simpa [degreeGateWordEnd] using degree_gate_word_end_append e [(t,r)] w
      have hLast : degreeGateWordLast p ((t,r)::w)=degreeGateWordLast (some t) w := by
        simpa [degreeGateWordLast] using degree_gate_word_last_append p [(t,r)] w
      constructor
      · intro h
        simp only [degreeGateDirectRoster,mem_biUnion,mem_insert,mem_image] at h
        obtain ⟨q,hq,hEq|⟨x,hx,z,hz,hh⟩⟩ := h
        · have hh := congrArg Prod.fst hEq
          simp at hh
        · obtain ⟨w',τ'⟩ := z
          simp only [degreeGateWordPrepend,Prod.mk.injEq,List.cons.injEq,Prod.mk.injEq] at hh
          rcases hh with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
          obtain ⟨hqT,hqp,hqe⟩ := mem_filter.mp hq
          obtain ⟨hne,hxe⟩ := mem_erase.mp hx
          obtain ⟨hw,hd,hτ,hτp,hInc⟩ := (hTail _ _).mp ((ih _ _ _ _).mp hz)
          exact ⟨⟨hqT,hqp,hqe,List.mem_toFinset.mp hxe,hne,hw⟩,by simpa using hd,
            hτ,hLast.symm ▸ hτp,hEnd.symm ▸ hInc⟩
      · rintro ⟨⟨htT,htp,hte,hxe,hne,hw⟩,hd,hτ,hτp,hInc⟩
        simp only [degreeGateDirectRoster,mem_biUnion,mem_insert,mem_image]
        have hW : DegreeGatePrivateWordOfferOK T r (some t) d w τ :=
          (hTail _ _).mpr ⟨hw,by simpa using hd,hτ,hLast ▸ hτp,hEnd ▸ hInc⟩
        exact ⟨t,mem_filter.mpr ⟨htT,htp,hte⟩,Or.inr
          ⟨r,mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hxe⟩,(w,τ),(ih _ _ _ _).mpr hW,rfl⟩⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectRoster
public import BookPrivateCavitySameMStaticTrueDegreeGateForkTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact positive word layer, without adding an unused final mark.
Each extension pays a true row and one of the actual child resources. -/
def longInjectiveWordLayer (T : Finset Offer) : ℕ→Edge→Option Offer→Finset DegreeGateWord
  | 0,_,_ => {[]}
  | k+1,e,p => (degreeGateFirstOffers T e p).biUnion fun t =>
      (degreeGateFirstChildren e t).biUnion fun f =>
        (longInjectiveWordLayer T k f (some t)).image (List.cons (t,f))

theorem longInjective_mem_wordLayer (T : Finset Offer) (W : DegreeGateWord)
    (e : Edge) (p : Option Offer) :
    W∈longInjectiveWordLayer T W.length e p ↔ degreeGateAllowedWord T e p W := by
  induction W generalizing e p with
  | nil => simp [longInjectiveWordLayer,degreeGateAllowedWord]
  | cons z W ih =>
    obtain ⟨t,f⟩ := z
    constructor
    · intro h
      obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨A,hA,hEq⟩ := Finset.mem_image.mp h
      obtain ⟨hHead,hTail⟩ := List.cons.inj hEq
      have hqEq : q = t := congrArg Prod.fst hHead
      have hrEq : r = f := congrArg Prod.snd hHead
      subst q
      subst r
      subst A
      obtain ⟨hT,hBack,hInc⟩ := Finset.mem_filter.mp hq
      obtain ⟨hNe,hC⟩ := Finset.mem_erase.mp hr
      exact ⟨hT,hBack,hInc,List.mem_toFinset.mp hC,hNe,(ih _ _).mp hA⟩
    · rintro ⟨hT,hBack,hInc,hC,hNe,hA⟩
      exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨hT,hBack,hInc⟩,
        Finset.mem_biUnion.mpr ⟨f,Finset.mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hC⟩,
          Finset.mem_image.mpr ⟨W,(ih _ _).mpr hA,rfl⟩⟩⟩

theorem longInjective_wordLayer_card (T : Finset Offer) (D : ℕ)
    (hRow : ∀ e p,(degreeGateFirstOffers T e p).card≤D) :
    ∀ k e p,(longInjectiveWordLayer T k e p).card≤(3*D)^k := by
  intro k
  induction k with
  | zero => intro e p; simp [longInjectiveWordLayer]
  | succ k ih =>
    intro e p
    unfold longInjectiveWordLayer
    calc
      _ ≤ (degreeGateFirstOffers T e p).card*(3*(3*D)^k) := by
        refine card_biUnion_le_card_mul _ _ _ fun t _=>?_
        refine (card_biUnion_le_card_mul _ _ ((3*D)^k) fun f _=>?_).trans ?_
        · exact (Finset.card_image_le).trans (ih f (some t))
        · apply Nat.mul_le_mul_right
          have H := Finset.card_erase_le (s:=t.edges.toFinset) (a:=e)
          exact H.trans (by
            have hL := List.toFinset_card_le t.edges
            simpa only [Offer.edges,List.length_cons,List.length_nil] using hL)
      _ ≤ D*(3*(3*D)^k) := Nat.mul_le_mul_right _ (hRow e p)
      _ = _ := by rw [pow_succ]; ring

/-- The last common indexed **offer** need not have the same child
edge. This exact decomposition keeps both outgoing foci separate. -/
theorem longInjective_last_common_raw_step
    (W V : DegreeGateWord) (k : ℕ) (h : DegreeGateSharedIndex W V k) :
    ∃ P t x y A B, P.length=k ∧
      W=P++(t,x)::A ∧ V=P++(t,y)::B := by
  obtain ⟨hW,hV,hEq⟩ := h
  have hP : W.take k=V.take k := congrArg Prod.fst hEq
  have hT : (W[k]).1=(V[k]).1 := congrArg Prod.snd hEq
  refine ⟨W.take k,(W[k]).1,(W[k]).2,(V[k]).2,W.drop (k+1),V.drop (k+1),?_,?_,?_⟩
  · simp [List.length_take,Nat.min_eq_left hW.le]
  · calc
      W = W.take k++W.drop k := (List.take_append_drop k W).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hW]
  · calc
      V = V.take k++V.drop k := (List.take_append_drop k V).symm
      _ = _ := by rw [←hP,List.drop_eq_getElem_cons hV,hT]

#print axioms longInjective_mem_wordLayer
#print axioms longInjective_wordLayer_card
#print axioms longInjective_last_common_raw_step
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

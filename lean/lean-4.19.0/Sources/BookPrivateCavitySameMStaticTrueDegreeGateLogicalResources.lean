module

public import BookPrivateCavitySameMStaticTrueDegreeGateLogicalRecursion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateDirectResources (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer) :
    Finset DegreeGateWord :=
  insert [] ((degreeGateDirectRoster T d e p).biUnion fun q=>degreeGateOfferWordProfile e q.1 q.2)

theorem degree_gate_direct_profile_live (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (q : DegreeGateWordOffer) (hq : q∈degreeGateDirectRoster T d e p) :
    degreeGateOfferWordProfile e q.1 q.2⊆degreeGateDirectResources T d e p := by
  intro w hw
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨q,hq,hw⟩)

theorem degree_gate_direct_child_roster (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (t : Offer) (r : Edge) (ht : t∈degreeGateFirstOffers T e p) (hr : r∈degreeGateFirstChildren e t)
    (q : DegreeGateWordOffer) :
    degreeGatePrependCandidate [(t,r)] q∈degreeGateDirectRoster T (d+1) e p ↔
      q∈degreeGateDirectRoster T d r (some t) := by
  obtain ⟨w,z⟩ := q
  have hA : degreeGateAllowedWord T e p [(t,r)] := by
    rw [show [(t,r)] = ([] : DegreeGateWord)++[(t,r)] from rfl,degree_gate_allowed_word_snoc]
    obtain ⟨ht0,hp,he⟩ := mem_filter.mp ht
    obtain ⟨hne,hr0⟩ := mem_erase.mp hr
    simpa [degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast,ht0,hp,he,hne] using
      (List.mem_toFinset.mp hr0)
  change ([(t,r)]++w,z)∈degreeGateDirectRoster T (d+1) e p ↔ _
  rw [degree_gate_direct_roster_spec,degree_gate_direct_roster_spec]
  unfold DegreeGatePrivateWordOfferOK
  rw [degree_gate_allowed_append,degree_gate_word_end_append,degree_gate_word_last_append]
  simp [hA,degreeGateWordEnd,degreeGateWordLast,Nat.add_comm,Nat.add_lt_add_iff_right]

theorem degree_gate_direct_child_resource_roster (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (t : Offer) (r : Edge)
    (ht : t∈degreeGateFirstOffers T e p) (hr : r∈degreeGateFirstChildren e t) :
    let H : DegreeGateWord := [(t,r)]
    (degreeGateDirectResources T (d+1) e p).filter (fun w=>H.IsPrefix w) =
      (degreeGateDirectResources T d r (some t)).image (degreeGatePrependResource H) := by
  intro H
  have hPair : ([],t)∈degreeGateDirectRoster T (d+1) e p := by
    exact mem_biUnion.mpr ⟨t,ht,mem_insert_self _ _⟩
  have hRes : (H : DegreeGateWord)∈degreeGateDirectResources T (d+1) e p := by
    apply degree_gate_direct_profile_live T (d+1) e p ([],t) hPair
    simpa [degreeGateOfferWordProfile,degreeGateWordEnd,H,degreeGateFirstChildren] using
      (mem_insert_of_mem (mem_image_of_mem (fun x => [(t,x)]) hr) :
        [(t,r)]∈insert [] ((degreeGateFirstChildren e t).image (fun x=>[(t,x)])))
  ext w
  constructor
  · intro h
    obtain ⟨hw,hp⟩ := mem_filter.mp h
    rcases mem_insert.mp hw with hn|hw
    · subst w; simp [H] at hp
    obtain ⟨q,hq,hW⟩ := mem_biUnion.mp hw
    by_cases hq0 : q=([],t)
    · subst q
      rcases mem_insert.mp hW with h0|hS
      · subst w; simp [H] at hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hS
      have hh : H=([] : DegreeGateWord)++[(t,x)] := hp.eq_of_length (by simp [H])
      exact mem_image.mpr ⟨[],mem_insert_self _ _,by simpa using hh⟩
    · have hpq : H.IsPrefix q.1 :=
        (degree_gate_prefix_profile e [] t r q hq0 w hW).mp hp
      obtain ⟨v,hv⟩ := hpq
      have hqEq : q=degreeGatePrependCandidate H (v,q.2) := Prod.ext hv.symm rfl
      have hIn : (v,q.2)∈degreeGateDirectRoster T d r (some t) :=
        (degree_gate_direct_child_roster T d e p t r ht hr _).mp (hqEq ▸ hq)
      rw [hqEq,degree_gate_profile_prefix_transport] at hW
      obtain ⟨z,hz,hEq⟩ := mem_image.mp hW
      exact mem_image.mpr ⟨z,degree_gate_direct_profile_live T d r (some t) _ hIn (by
        simpa [H,degreeGateWordEnd] using hz),hEq⟩
  · rintro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨?_,List.prefix_append _ _⟩
    rcases mem_insert.mp hz with rfl|hz
    · simpa using hRes
    obtain ⟨q,hq,hz⟩ := mem_biUnion.mp hz
    have hQ := (degree_gate_direct_child_roster T d e p t r ht hr q).mpr hq
    apply degree_gate_direct_profile_live T (d+1) e p _ hQ
    change H++z∈degreeGateOfferWordProfile e (H++q.1) q.2
    rw [degree_gate_profile_prefix_transport]
    exact mem_image.mpr ⟨z,by simpa [H,degreeGateWordEnd] using hz,rfl⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

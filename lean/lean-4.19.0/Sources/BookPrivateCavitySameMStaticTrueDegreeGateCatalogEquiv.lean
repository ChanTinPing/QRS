module

public import BookPrivateCavitySameMStaticTrueDegreeGateCatalogAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_catalog_address_inj (T : Finset Offer) (n : ℕ) :
    ∀ e p,Function.Injective (degreeGateCatalogAddress T n e p) := by
  induction n with
  | zero => intro _ _ q; exact PEmpty.elim q
  | succ n ih =>
    intro e p a b H
    obtain ⟨u,x⟩ := a
    obtain ⟨v,y⟩ := b
    cases x with
    | none =>
      cases y with
      | none =>
        have ht : u.1=v.1 := congrArg Prod.snd H
        have ht' := Subtype.ext ht
        subst v
        rfl
      | some y =>
        rcases y with l|r <;> exfalso <;>
          simpa [degreeGateCatalogAddress,degreeGateWordPrepend] using congrArg Prod.fst H
    | some x =>
      cases y with
      | none =>
        rcases x with l|r <;> exfalso <;>
          simpa [degreeGateCatalogAddress,degreeGateWordPrepend] using congrArg Prod.fst H
      | some y =>
        rcases x with l|r <;> rcases y with l'|r'
        all_goals
          have hQ := congrArg Prod.fst H
          simp only [degreeGateCatalogAddress,id_eq,degreeGateWordPrepend,List.cons.injEq,Prod.mk.injEq] at hQ
        · have hv := Subtype.ext hQ.1.1
          subst v
          have hTail := congrArg Prod.snd H
          simp only [degreeGateCatalogAddress,id_eq,degreeGateWordPrepend] at hTail
          have hz := ih _ _ (Prod.ext hQ.2 hTail)
          subst l'
          rfl
        · have hv := Subtype.ext hQ.1.1
          subst v
          have hU : u.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ u.2
          exact False.elim ((degree_gate_edge_catalog_children T e u.1 (mem_filter.mp hU).2.2).2 hQ.1.2)
        · have hv := Subtype.ext hQ.1.1
          subst v
          have hU : u.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ u.2
          exact False.elim ((degree_gate_edge_catalog_children T e u.1 (mem_filter.mp hU).2.2).2 hQ.1.2.symm)
        · have hv := Subtype.ext hQ.1.1
          subst v
          have hTail := congrArg Prod.snd H
          simp only [degreeGateCatalogAddress,id_eq,degreeGateWordPrepend] at hTail
          have hz := ih _ _ (Prod.ext hQ.2 hTail)
          subst r'
          rfl

theorem degree_gate_catalog_address_surj (T : Finset Offer) (n : ℕ) :
    ∀ e p (z : DegreeGateWord×Offer),z∈degreeGateDirectRoster T n e p →
      ∃ x,degreeGateCatalogAddress T n e p x=z := by
  induction n with
  | zero =>
    intro e p z h
    simp [degreeGateDirectRoster] at h
  | succ n ih =>
    intro e p z hz
    obtain ⟨t,ht,hZ⟩ := mem_biUnion.mp hz
    let q : (degreeGateEdgeCatalog T).privateOffers e p :=
      ⟨t,(degree_gate_edge_catalog_first T e p).symm ▸ ht⟩
    rcases mem_insert.mp hZ with H|H
    · exact ⟨⟨q,none⟩,H.symm⟩
    · obtain ⟨r,hr,hR⟩ := mem_biUnion.mp H
      obtain ⟨u,hu,huZ⟩ := mem_image.mp hR
      rw [(degree_gate_edge_catalog_children T e t (mem_filter.mp ht).2.2).1] at hr
      rcases mem_insert.mp hr with h|h
      · subst r
        obtain ⟨l,hl⟩ := ih _ _ u hu
        exact ⟨⟨q,some (.inl l)⟩,(congrArg (degreeGateWordPrepend _) hl).trans huZ⟩
      · have hr := mem_singleton.mp h
        subst r
        obtain ⟨r,hr⟩ := ih _ _ u hu
        exact ⟨⟨q,some (.inr r)⟩,(congrArg (degreeGateWordPrepend _) hr).trans huZ⟩

def degreeGateCatalogRosterEquiv (T : Finset Offer) (n : ℕ) (e : Edge) (p : Option Offer) :
    (degreeGateEdgeCatalog T).GatedTapeIndex n e p ≃ {x // x∈degreeGateDirectRoster T n e p} :=
  Equiv.ofBijective (fun x=>⟨degreeGateCatalogAddress T n e p x,degree_gate_catalog_address_mem T n e p x⟩)
    ⟨fun _ _ h=>degree_gate_catalog_address_inj T n e p (congrArg Subtype.val h),
      fun y=>by
        obtain ⟨x,h⟩ := degree_gate_catalog_address_surj T n e p y.1 y.2
        exact ⟨x,Subtype.ext h⟩⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

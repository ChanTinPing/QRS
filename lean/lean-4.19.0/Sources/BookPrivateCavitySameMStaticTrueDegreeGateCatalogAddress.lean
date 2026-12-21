module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectIndex
public import BookPrivateCavitySameMStaticTrueDegreeGateTapeFlatten
public import BookPrivateCavityHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateEdgeCatalog (T : Finset Offer) : Catalog (E:=Edge) (T:=Offer) :=
  cutCatalog T (fun t=>t.edges.toFinset) degree_gate_offer_card

theorem degree_gate_edge_catalog_first (T : Finset Offer) (e : Edge) (p : Option Offer) :
    (degreeGateEdgeCatalog T).privateOffers e p=degreeGateFirstOffers T e p := by
  cases p with
  | none =>
    ext t
    simp [degreeGateEdgeCatalog,cutCatalog,Catalog.privateOffers,degreeGateFirstOffers]
  | some p =>
    ext t
    simp [degreeGateEdgeCatalog,cutCatalog,Catalog.privateOffers,degreeGateFirstOffers,and_comm,and_assoc,
      and_left_comm]

theorem degree_gate_edge_catalog_children (T : Finset Offer) (e : Edge) (t : Offer)
    (ht : e∈t.edges) :
    let C := degreeGateEdgeCatalog T
    degreeGateFirstChildren e t={C.left e t,C.right e t}∧C.left e t≠C.right e t :=
  cutCatalog_children T (fun q=>q.edges.toFinset) degree_gate_offer_card e t (List.mem_toFinset.mpr ht)

def degreeGateCatalogAddress (T : Finset Offer) :
    ∀ n e p,(degreeGateEdgeCatalog T).GatedTapeIndex n e p→DegreeGateWord×Offer
  | 0,_,_,x=>PEmpty.elim x
  | n+1,e,p,x=>by
    let C := degreeGateEdgeCatalog T
    change (Σ q : C.privateOffers e p, Option
      (C.GatedTapeIndex n (C.left e q.1) (some q.1) ⊕
       C.GatedTapeIndex n (C.right e q.1) (some q.1))) at x
    exact match x with
    | ⟨q,none⟩ => ([],q.1)
    | ⟨q,some (.inl l)⟩ => degreeGateWordPrepend (q.1,C.left e q.1)
        (degreeGateCatalogAddress T n (C.left e q.1) (some q.1) l)
    | ⟨q,some (.inr r)⟩ => degreeGateWordPrepend (q.1,C.right e q.1)
        (degreeGateCatalogAddress T n (C.right e q.1) (some q.1) r)

theorem degree_gate_catalog_address_tag (T : Finset Offer) (n : ℕ) :
    ∀ e p (q : (degreeGateEdgeCatalog T).GatedTapeIndex n e p),
    (degreeGateCatalogAddress T n e p q).2=(degreeGateEdgeCatalog T).gatedTapeTag n e p q := by
  induction n with
  | zero => exact fun _ _ q=>PEmpty.elim q
  | succ n ih =>
    intro e p
    rintro ⟨q,_|s⟩
    · rfl
    · rcases s with l|r
      · exact ih _ _ l
      · exact ih _ _ r

theorem degree_gate_catalog_address_mem (T : Finset Offer) (n : ℕ) :
    ∀ e p (q : (degreeGateEdgeCatalog T).GatedTapeIndex n e p),
    degreeGateCatalogAddress T n e p q∈degreeGateDirectRoster T n e p := by
  induction n with
  | zero => exact fun _ _ q=>PEmpty.elim q
  | succ n ih =>
    intro e p
    rintro ⟨q,_|s⟩
    all_goals
      have hq : q.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ q.2
    · exact mem_biUnion.mpr ⟨q.1,hq,mem_insert_self _ _⟩
    · have hc := (degree_gate_edge_catalog_children T e q.1 (mem_filter.mp hq).2.2).1
      rcases s with l|r
      · exact mem_biUnion.mpr ⟨q.1,hq,mem_insert_of_mem (mem_biUnion.mpr
          ⟨(degreeGateEdgeCatalog T).left e q.1,by rw [hc]; simp,
            mem_image_of_mem _ (ih _ _ l)⟩)⟩
      · exact mem_biUnion.mpr ⟨q.1,hq,mem_insert_of_mem (mem_biUnion.mpr
          ⟨(degreeGateEdgeCatalog T).right e q.1,by rw [hc]; simp,
            mem_image_of_mem _ (ih _ _ r)⟩)⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

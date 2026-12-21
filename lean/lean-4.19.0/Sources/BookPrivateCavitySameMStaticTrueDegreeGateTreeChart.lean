module

public import BookPrivateCavitySameMStaticTrueDegreeGateLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateBirthParent (t : Offer) : Edge := (t.a,t.b)

def degreeGateBirthChild (t : Offer) (e : Edge) : Prop :=
  e=(t.a,t.c) ∨ e=(t.b,t.c)

structure DegreeGateTreeChart (s : DegreeGateCoverChart) : Prop where
  root_mem : (0,1)∈s.graph
  unique_birth : ∀ e∈s.graph,e≠(0,1)→∃! t,t∈s.roster ∧ degreeGateBirthChild t e

theorem degree_gate_tree_start (a b : ℕ) (t : Offer) : DegreeGateTreeChart (degreeGateCoverStart a b t) := by
  refine ⟨by simp [degreeGateCoverStart],?_⟩
  intro e he hn
  exact False.elim (hn (by simpa [degreeGateCoverStart] using he))

theorem degree_gate_child_top (t : Offer) (e : Edge) (h : degreeGateBirthChild t e) : e.2=t.c := by
  rcases h with rfl|rfl <;> rfl

theorem degree_gate_offer_top_bound (s : DegreeGateCoverChart) (t : Offer) (ht : t∈s.roster) :
    t.c<s.next := (s.ord _ (s.live t ht).2.1).2

theorem degree_gate_tree_birth (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges → s.physical t≠T) :
    DegreeGateTreeChart (degreeGateCoverBirth s e he w T hLabel hUnused) := by
  let c := degreeGateCoverBirth s e he w T hLabel hUnused
  let q := degreeGateSyntheticOffer s e he
  refine ⟨(degree_gate_birth_extends s e he w T hLabel hUnused).sub _ hs.root_mem,?_⟩
  intro r hr hn
  change r∈(e.1,s.next)::(e.2,s.next)::s.graph at hr
  have hCases : r=(e.1,s.next) ∨ r=(e.2,s.next) ∨ r∈s.graph := by simpa using hr
  rcases hCases with hOne|hTwo|hOld
  · subst r
    refine ⟨q,⟨mem_insert_self _ _,Or.inl rfl⟩,?_⟩
    intro t ⟨ht,hCh⟩
    rcases mem_insert.mp ht with h|h
    · exact h
    · exact False.elim ((Nat.lt_irrefl s.next) (by
        simpa [←degree_gate_child_top t _ hCh] using degree_gate_offer_top_bound s t h))
  · subst r
    refine ⟨q,⟨mem_insert_self _ _,Or.inr rfl⟩,?_⟩
    intro t ⟨ht,hCh⟩
    rcases mem_insert.mp ht with h|h
    · exact h
    · exact False.elim ((Nat.lt_irrefl s.next) (by
        simpa [←degree_gate_child_top t _ hCh] using degree_gate_offer_top_bound s t h))
  · obtain ⟨t,⟨ht,hCh⟩,hUnique⟩ := hs.unique_birth r hOld hn
    refine ⟨t,⟨mem_insert_of_mem ht,hCh⟩,?_⟩
    intro u ⟨hu,hUC⟩
    rcases mem_insert.mp hu with h|h
    · subst u
      have hsOrd := (s.ord r hOld).2
      have hTop : r.2=s.next := degree_gate_child_top q r hUC
      exact False.elim (hsOrd.ne hTop)
    · exact hUnique _ ⟨h,hUC⟩

theorem degree_gate_tree_ensure (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (e : Edge) (t : Offer) :
    DegreeGateTreeChart (degreeGateEnsure s e t) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_tree_birth s hs _ _ _ _ _ _
      · exact hs
    · exact hs
  · exact hs

theorem degree_gate_tree_fill (A : List (Edge×Offer)) (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) :
    DegreeGateTreeChart (degreeGateFill A s) := by
  induction A generalizing s with
  | nil => exact hs
  | cons t A ih => exact ih _ (degree_gate_tree_ensure s hs t.1 t.2)

theorem degree_gate_tree_layers (T : Finset Offer) (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (k : ℕ) : DegreeGateTreeChart (degreeGateLayers T s k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact degree_gate_tree_fill _ _ ih

theorem degree_gate_tree_parent_decreases (s : DegreeGateCoverChart) (e : Edge)
    (t : Offer) (ht : t∈s.roster) (h : degreeGateBirthChild t e) :
    degreeGateBirthParent t∈s.graph ∧ (degreeGateBirthParent t).2<e.2 :=
  ⟨(s.live t ht).1,by rw [degree_gate_child_top t e h]; exact t.bc⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateBranchWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every synthetic triangle consists of the parent and two spokes of
one birth. This property is about the selected incidence-cover
geometry, not about absence of further edges in the physical host. -/
def degreeGateTrianglesAreBirths (s : DegreeGateCoverChart) : Prop :=
  ∀ t,Eligible s.graph t→t∈s.roster

theorem degree_gate_triangles_start (u v : ℕ) (t0 : Offer) :
    degreeGateTrianglesAreBirths (degreeGateCoverStart u v t0) := by
  intro t ht
  have h : (t.b,t.c)=(0,1) := by
    simpa [degreeGateCoverStart] using ht.2.1
  have hb := congrArg Prod.fst h
  have hab := t.ab
  change t.b=0 at hb
  omega

theorem degree_gate_triangles_birth (s : DegreeGateCoverChart) (hs : degreeGateTrianglesAreBirths s)
    (e : Edge) (he : e∈s.graph) (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges→s.physical t≠T) :
    degreeGateTrianglesAreBirths (degreeGateCoverBirth s e he w T hLabel hUnused) := by
  let c := degreeGateCoverBirth s e he w T hLabel hUnused
  let Q := degreeGateSyntheticOffer s e he
  intro t ht
  have hTop' := (c.ord _ ht.2.1).2
  have hTop : t.c≤s.next := by change t.c<s.next+1 at hTop'; omega
  by_cases hEq : t.c=s.next
  · have ha : (t.a,t.c)=(e.1,s.next) ∨ (t.a,t.c)=(e.2,s.next) := by
      rcases List.mem_cons.mp ht.2.2 with h|h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h|h
        · exact Or.inr h
        · have hO := (s.ord _ h).2
          change t.c<s.next at hO
          rw [hEq] at hO
          exact (Nat.lt_irrefl _ hO).elim
    have hb : (t.b,t.c)=(e.1,s.next) ∨ (t.b,t.c)=(e.2,s.next) := by
      rcases List.mem_cons.mp ht.2.1 with h|h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h|h
        · exact Or.inr h
        · have hO := (s.ord _ h).2
          change t.c<s.next at hO
          rw [hEq] at hO
          exact (Nat.lt_irrefl _ hO).elim
    have hL : t.a=e.1 ∧ t.b=e.2 := by
      have hAB := t.ab
      have heAB := (s.ord e he).1
      rcases ha with ha|ha <;> rcases hb with hb|hb <;>
        have ha' := congrArg Prod.fst ha <;> have hb' := congrArg Prod.fst hb <;>
        dsimp only at ha' hb' <;> omega
    have hQ : t=Q := by
      rcases t with ⟨a,b,d,hab,hbd⟩
      dsimp [Q,degreeGateSyntheticOffer] at hEq hL ⊢
      rcases hL with ⟨rfl,rfl⟩
      subst d
      rfl
    exact hQ.symm ▸ mem_insert_self _ _
  · have hT : Eligible s.graph t := by
      apply eligible_iff_edges.mpr
      intro r hr
      have hM := eligible_iff_edges.mp ht r hr
      have hrTop : r.2<s.next := by
        have hb := t.bc
        simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl <;> dsimp <;> omega
      rcases List.mem_cons.mp hM with h|h
      · rw [h] at hrTop
        exact False.elim (Nat.lt_irrefl _ hrTop)
      · rcases List.mem_cons.mp h with h|h
        · rw [h] at hrTop
          exact False.elim (Nat.lt_irrefl _ hrTop)
        · exact h
    exact mem_insert_of_mem (hs t hT)

theorem degree_gate_triangles_ensure (s : DegreeGateCoverChart) (hs : degreeGateTrianglesAreBirths s)
    (e : Edge) (t : Offer) : degreeGateTrianglesAreBirths (degreeGateEnsure s e t) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_triangles_birth s hs _ _ _ _ _ _
      · exact hs
    · exact hs
  · exact hs

theorem degree_gate_triangles_fill (A : List (Edge×Offer)) (s : DegreeGateCoverChart)
    (hs : degreeGateTrianglesAreBirths s) : degreeGateTrianglesAreBirths (degreeGateFill A s) := by
  induction A generalizing s with
  | nil => exact hs
  | cons t A ih => exact ih _ (degree_gate_triangles_ensure s hs t.1 t.2)

theorem degree_gate_triangles_layers (T : Finset Offer) (s : DegreeGateCoverChart)
    (hs : degreeGateTrianglesAreBirths s) (d : ℕ) :
    degreeGateTrianglesAreBirths (degreeGateLayers T s d) := by
  induction d with
  | zero => exact hs
  | succ d ih => exact degree_gate_triangles_fill _ _ ih

def degreeGatePositiveSupport (X : Finset Offer) : Finset Edge :=
  insert (0,1) (X.biUnion fun t=>{(t.a,t.c),(t.b,t.c)})

theorem degree_gate_selected_triangles_born (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (hT : degreeGateTrianglesAreBirths s) (X : Finset Offer) (hX : X⊆s.roster)
    (t : Offer) (ht : t.edges.toFinset⊆degreeGatePositiveSupport X) :
    t∈X := by
  have hSub : degreeGatePositiveSupport X⊆s.graph.toFinset := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact List.mem_toFinset.mpr hs.root_mem
    · obtain ⟨q,hq,hR⟩ := mem_biUnion.mp hr
      rcases mem_insert.mp hR with rfl|hR
      · exact List.mem_toFinset.mpr (s.live q (hX hq)).2.2
      · rw [mem_singleton] at hR
        subst r
        exact List.mem_toFinset.mpr (s.live q (hX hq)).2.1
  have htR := hT t ((degree_gate_set_eligible s.graph t).mp (ht.trans hSub))
  let r : Edge := (t.a,t.c)
  have hC : degreeGateBirthChild t r := Or.inl rfl
  have hIn : r∈degreeGatePositiveSupport X := ht (List.mem_toFinset.mpr (by simp [r,Offer.edges]))
  rcases mem_insert.mp hIn with h|h
  · exact False.elim (degree_gate_child_ne_root t r hC h)
  · obtain ⟨q,hq,hChild⟩ := mem_biUnion.mp h
    have hcQ : degreeGateBirthChild q r := by
      simpa [degreeGateBirthChild] using hChild
    obtain ⟨u,_,hUnique⟩ := hs.unique_birth r (List.mem_toFinset.mp (hSub (ht (List.mem_toFinset.mpr
      (by simp [r,Offer.edges]))))) (degree_gate_child_ne_root t r hC)
    exact ((hUnique t ⟨htR,hC⟩).trans (hUnique q ⟨hX hq,hcQ⟩).symm).symm ▸ hq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

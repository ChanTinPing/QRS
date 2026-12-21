module

public import BookPrivateCavitySameMStaticTrueDegreeGateOfferAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def DegreeGateDepthBound (s : DegreeGateCoverChart) (h : DegreeGateTreeChart s) (d : ℕ) : Prop :=
  ∀ e : Edge, ∀ he : e∈s.graph,(degreeGateResourceAddress s h e he).length≤d

theorem degree_gate_birth_address_bound (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (d : ℕ)
    (hPrev : DegreeGateDepthBound s hs (d+1)) (hPar : (degreeGateResourceAddress s hs e he).length≤d)
    (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges → s.physical t≠T) :
    DegreeGateDepthBound (degreeGateCoverBirth s e he w T hLabel hUnused)
      (degree_gate_tree_birth s hs e he w T hLabel hUnused) (d+1) := by
  let u := degreeGateCoverBirth s e he w T hLabel hUnused
  let hu := degree_gate_tree_birth s hs e he w T hLabel hUnused
  let hExt := degree_gate_birth_extends s e he w T hLabel hUnused
  let t := degreeGateSyntheticOffer s e he
  have ht : t∈u.roster := Finset.mem_insert_self _ _
  have hAddr (r : Edge) (hr : r∈u.graph) (hChild : degreeGateBirthChild t r) :
      (degreeGateResourceAddress u hu r hr).length≤d+1 := by
    rw [degree_gate_birth_address_of_known u hu t ht r hr hChild]
    have hEq : degreeGateResourceAddress u hu (degreeGateBirthParent t)
        (degree_gate_tree_parent_decreases u r t ht hChild).1 =
        degreeGateResourceAddress s hs e he := by
      exact degree_gate_address_extends hs hu hExt e he
    rw [hEq,List.length_append]
    simp only [List.length_singleton]
    omega
  intro r hr
  change r∈(e.1,s.next)::(e.2,s.next)::s.graph at hr
  rcases List.mem_cons.mp hr with h|h
  · exact hAddr r hr (Or.inl h)
  · rcases List.mem_cons.mp h with h|h
    · exact hAddr r hr (Or.inr h)
    · exact (congrArg List.length (degree_gate_address_extends hs hu hExt r h)).le.trans (hPrev r h)

theorem degree_gate_ensure_address_bound (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (t : Offer) (d : ℕ)
    (hPrev : DegreeGateDepthBound s hs (d+1)) (hPar : (degreeGateResourceAddress s hs e he).length≤d) :
    DegreeGateDepthBound (degreeGateEnsure s e t) (degree_gate_tree_ensure s hs e t) (d+1) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_birth_address_bound s hs e he d hPrev hPar _ _ _ _
      · exact hPrev
    · exact hPrev
  · contradiction

theorem degree_gate_fill_address_bound (A : List (Edge×Offer)) (s u : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hu : DegreeGateTreeChart u) (hExt : DegreeGateExtends s u)
    (d : ℕ) (hS : DegreeGateDepthBound s hs d) (hU : DegreeGateDepthBound u hu (d+1))
    (hA : ∀ t∈A,t.1∈s.graph) :
    DegreeGateDepthBound (degreeGateFill A u) (degree_gate_tree_fill A u hu) (d+1) := by
  induction A generalizing u with
  | nil => exact hU
  | cons t A ih =>
    have hE := hA t (by simp)
    have he := hExt.sub t.1 hE
    have hPar : (degreeGateResourceAddress u hu t.1 he).length≤d :=
      (congrArg List.length (degree_gate_address_extends hs hu hExt t.1 hE)).le.trans (hS t.1 hE)
    exact ih _ _ (hExt.trans (degree_gate_ensure_extends u t.1 t.2))
      (degree_gate_ensure_address_bound u hu t.1 he t.2 d hU hPar) (fun o ho=>hA o (by simp [ho]))

theorem degree_gate_layer_address_bound (T : Finset Offer) (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (d : ℕ) (h : DegreeGateDepthBound s hs d) :
    DegreeGateDepthBound (degreeGateLayer T s)
      (degree_gate_tree_fill _ s hs) (d+1) := by
  apply degree_gate_fill_address_bound _ s s hs hs (DegreeGateExtends.refl _) d h
    (fun e he=>(h e he).trans (Nat.le_succ _))
  intro t ht
  obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  exact he

theorem degree_gate_root_layers_address_bound (u v : ℕ) (base : Offer) (T : Finset Offer) (d : ℕ) :
    DegreeGateDepthBound (degreeGateLayers T (degreeGateCoverStart u v base) d)
      (degree_gate_tree_layers T _ (degree_gate_tree_start u v base) d) d := by
  induction d with
  | zero =>
    intro e he
    have h : e=(0,1) := by simpa [degreeGateLayers,degreeGateCoverStart] using he
    subst e
    rw [degree_gate_resource_address_root]
    exact le_rfl
  | succ d ih => exact degree_gate_layer_address_bound T _ _ d ih
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

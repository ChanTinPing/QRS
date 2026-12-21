module

public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGatePaintEdge (φ : ℕ→ℕ) (e : Edge) : Edge :=
  canonicalEdge (φ e.1) (φ e.2)

structure DegreeGateCoverChart where
  next : ℕ
  φ : ℕ→ℕ
  graph : Graph
  roster : Finset Offer
  physical : Offer→Offer
  nodup : graph.Nodup
  ord : ∀ e∈graph,e.1<e.2 ∧ e.2<next
  live : ∀ t∈roster,Eligible graph t
  label : ∀ t∈roster,t.edges.toFinset.image (degreeGatePaintEdge φ)=(physical t).edges.toFinset
  localUnique : ∀ t∈roster,∀ u∈roster,
    physical t=physical u → (∃ e,e∈t.edges ∧ e∈u.edges) → t=u

def degreeGateCoverStart (u v : ℕ) (t0 : Offer) : DegreeGateCoverChart where
  next := 2
  φ := fun i=>if i=0 then u else v
  graph := [(0,1)]
  roster := ∅
  physical := fun _=>t0
  nodup := by simp
  ord := by intro e he; simp at he; subst e; decide
  live := by simp
  label := by simp
  localUnique := by simp

theorem degree_gate_fresh_label_old (s : DegreeGateCoverChart) (w : ℕ) (e : Edge) (he : e∈s.graph) :
    degreeGatePaintEdge (Function.update s.φ s.next w) e=degreeGatePaintEdge s.φ e := by
  obtain ⟨h1,h2⟩ := s.ord e he
  have h0 := h1.trans h2
  simp [degreeGatePaintEdge,Function.update_of_ne h0.ne,Function.update_of_ne h2.ne]

def degreeGateSyntheticOffer (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph) : Offer :=
  ⟨e.1,e.2,s.next,(s.ord e he).1,(s.ord e he).2⟩

theorem degree_gate_synthetic_new (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph) :
    degreeGateSyntheticOffer s e he∉s.roster := by
  intro ht
  have hMem := (s.live _ ht).2.1
  have hOrd := (s.ord _ hMem).2
  exact (Nat.lt_irrefl s.next) hOrd

theorem degree_gate_synthetic_only_parent (s : DegreeGateCoverChart)
    (e : Edge) (he : e∈s.graph) (r : Edge)
    (hr : r∈(degreeGateSyntheticOffer s e he).edges) (hOld : r∈s.graph) : r=e := by
  have hOrd := (s.ord r hOld).2
  have hR : r=(e.1,e.2) ∨ r=(e.2,s.next) ∨ r=(e.1,s.next) := by
    simpa [degreeGateSyntheticOffer,Offer.edges] using hr
  rcases hR with h|h|h
  · exact h.trans (Prod.eta _)
  · rw [h] at hOrd
    exact False.elim ((Nat.lt_irrefl _) hOrd)
  · rw [h] at hOrd
    exact False.elim ((Nat.lt_irrefl _) hOrd)

set_option maxHeartbeats 500000 in
/-- A genuine chronological nonbacktracking cover birth: share only the
existing parent resource and allocate two fresh synthetic resources.
The physical label is allowed to repeat on distinct synthetic vertices. -/
def degreeGateCoverBirth (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph)
    (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges → s.physical t≠T) : DegreeGateCoverChart := by
  classical
  let Q := degreeGateSyntheticOffer s e he
  let G := (e.1,s.next)::(e.2,s.next)::s.graph
  let φ := Function.update s.φ s.next w
  let tag := Function.update s.physical Q T
  have he₁ := (s.ord e he).1
  have he₂ := (s.ord e he).2
  have he₀ := he₁.trans he₂
  have hFresh (a : ℕ) : (a,s.next)∉s.graph := fun h => (Nat.lt_irrefl _) (s.ord _ h).2
  have hNe : (e.1,s.next)≠(e.2,s.next) := fun eq=>he₁.ne (congrArg Prod.fst eq)
  have hSub : ∀ r∈s.graph,r∈G := by intro r hr; simp [G,hr]
  have hQ : Q∉s.roster := degree_gate_synthetic_new s e he
  have hTag (t : Offer) (ht : t∈s.roster) : tag t=s.physical t := by
    have hne : t≠Q := by intro h; subst t; exact hQ ht
    exact Function.update_of_ne hne T s.physical
  refine ⟨s.next+1,φ,G,insert Q s.roster,tag,?_,?_,?_,?_,?_⟩
  · simp [G,hNe,hFresh,s.nodup]
  · intro r hr
    change r∈(e.1,s.next)::(e.2,s.next)::s.graph at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨he₀,Nat.lt_succ_self _⟩
    · rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨he₂,Nat.lt_succ_self _⟩
      · exact ⟨(s.ord r hr).1,Nat.lt_succ_of_lt (s.ord r hr).2⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · simp [Q,Eligible,degreeGateSyntheticOffer,G,he]
    · exact eligible_iff_edges.mpr (fun r hr=>hSub r (eligible_iff_edges.mp (s.live t ht) r hr))
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · unfold tag; rw [Function.update_self]; exact hLabel
    · rw [hTag t ht,←s.label t ht]
      apply image_congr
      intro r hr
      exact degree_gate_fresh_label_old s w r (eligible_iff_edges.mp (s.live t ht) r (List.mem_toFinset.mp hr))
  · intro t ht u hu hEq hShared
    rcases mem_insert.mp ht with rfl|ht <;> rcases mem_insert.mp hu with rfl|hu
    · rfl
    · obtain ⟨r,hrQ,hru⟩ := hShared
      have hrOld := eligible_iff_edges.mp (s.live u hu) r hru
      have heq := degree_gate_synthetic_only_parent s e he r hrQ hrOld
      rw [heq] at hru
      have hQt : tag Q=T := Function.update_self _ _ _
      rw [hQt,hTag u hu] at hEq
      exact False.elim ((hUnused u hu hru) hEq.symm)
    · obtain ⟨r,hrt,hrQ⟩ := hShared
      have hrOld := eligible_iff_edges.mp (s.live t ht) r hrt
      have heq := degree_gate_synthetic_only_parent s e he r hrQ hrOld
      rw [heq] at hrt
      have hQt : tag Q=T := Function.update_self _ _ _
      rw [hQt,hTag t ht] at hEq
      exact False.elim ((hUnused t ht hrt) hEq)
    · rw [hTag t ht,hTag u hu] at hEq
      exact s.localUnique t ht u hu hEq hShared

theorem degree_gate_same_type_resource_disjoint (s : DegreeGateCoverChart)
    {t u : Offer} (ht : t∈s.roster) (hu : u∈s.roster) (hne : t≠u)
    (htype : s.physical t=s.physical u) :
    Disjoint t.edges.toFinset u.edges.toFinset := by
  apply disjoint_left.mpr
  intro e het heu
  exact hne (s.localUnique t ht u hu htype ⟨e,List.mem_toFinset.mp het,List.mem_toFinset.mp heu⟩)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

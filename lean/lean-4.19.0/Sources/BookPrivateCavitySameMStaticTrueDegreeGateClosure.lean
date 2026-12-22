module

public import BookPrivateCavitySameMStaticTrueDegreeGateBuild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

structure DegreeGateExtends (s u : DegreeGateCoverChart) : Prop where
  next_le : s.next≤u.next
  sub : ∀ e∈s.graph,e∈u.graph
  roster_sub : s.roster⊆u.roster
  φ_eq : ∀ e<s.next,u.φ e=s.φ e
  tag_eq : ∀ t∈s.roster,u.physical t=s.physical t

theorem DegreeGateExtends.refl (s : DegreeGateCoverChart) : DegreeGateExtends s s :=
  ⟨le_rfl,fun _ h=>h,Subset.rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem DegreeGateExtends.trans {s u z : DegreeGateCoverChart}
    (h : DegreeGateExtends s u) (h' : DegreeGateExtends u z) : DegreeGateExtends s z :=
  ⟨h.next_le.trans h'.next_le,fun e he=>h'.sub e (h.sub e he),
    h.roster_sub.trans h'.roster_sub,fun i hi=>(h'.φ_eq i (hi.trans_le h.next_le)).trans (h.φ_eq i hi),
    fun t ht=>(h'.tag_eq t (h.roster_sub ht)).trans (h.tag_eq t ht)⟩

theorem DegreeGateExtends.edgeLabel {s u : DegreeGateCoverChart} (h : DegreeGateExtends s u)
    (e : Edge) (he : e∈s.graph) : degreeGatePaintEdge u.φ e=degreeGatePaintEdge s.φ e := by
  have hOrd := s.ord e he
  unfold degreeGatePaintEdge
  rw [h.φ_eq _ (hOrd.1.trans hOrd.2),h.φ_eq _ hOrd.2]

theorem DegreeGateExtends.full {s u : DegreeGateCoverChart} (h : DegreeGateExtends s u)
    (e : Edge) (he : e∈s.graph) (T : Offer) (hFull : degreeGateFullAt s T e) :
    degreeGateFullAt u T e := by
  intro hInc
  rw [h.edgeLabel e he] at hInc
  obtain ⟨o,ho,hTag,hMem⟩ := hFull hInc
  exact ⟨o,h.roster_sub ho,(h.tag_eq o ho).trans hTag,hMem⟩

theorem degree_gate_birth_extends (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph)
    (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges → s.physical t≠T) :
    DegreeGateExtends s (degreeGateCoverBirth s e he w T hLabel hUnused) := by
  refine ⟨Nat.le_succ _,?_,?_,?_,?_⟩
  · intro r hr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  · exact subset_insert _ _
  · intro j hj
    exact Function.update_of_ne hj.ne _ _
  · intro t ht
    have hNe : t≠degreeGateSyntheticOffer s e he := fun h=>degree_gate_synthetic_new s e he (h ▸ ht)
    exact Function.update_of_ne hNe _ _

theorem degree_gate_birth_full (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph)
    (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges → s.physical t≠T) :
    degreeGateFullAt (degreeGateCoverBirth s e he w T hLabel hUnused) T e := by
  intro _
  let Q := degreeGateSyntheticOffer s e he
  refine ⟨Q,mem_insert_self Q s.roster,?_,?_⟩
  · classical
    change Function.update s.physical Q T Q=T
    rw [Function.update_self]
  · simp [Q,degreeGateSyntheticOffer,Offer.edges]

def degreeGateEnsure (s : DegreeGateCoverChart) (e : Edge) (T : Offer) : DegreeGateCoverChart :=
  if he : e∈s.graph then
    if hPivot : degreeGatePaintEdge s.φ e∈T.edges then
      if hMiss : ¬degreeGateFullAt s T e then
        let w := Classical.choose (degree_gate_birth_available s e he T hPivot)
        degreeGateCoverBirth s e he w T (Classical.choose_spec (degree_gate_birth_available s e he T hPivot))
          (fun t ht hmem htype=>hMiss (fun _=>⟨t,ht,htype,hmem⟩))
      else s
    else s
  else s

theorem degree_gate_ensure_extends (s : DegreeGateCoverChart) (e : Edge) (T : Offer) :
    DegreeGateExtends s (degreeGateEnsure s e T) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_birth_extends _ _ _ _ _ _ _
      · exact DegreeGateExtends.refl _
    · exact DegreeGateExtends.refl _
  · exact DegreeGateExtends.refl _

theorem degree_gate_ensure_full (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph) (T : Offer) :
    degreeGateFullAt (degreeGateEnsure s e T) T e := by
  unfold degreeGateEnsure
  rw [dite_eq_left he]
  split
  · split
    · exact degree_gate_birth_full _ _ _ _ _ _ _
    · exact Classical.byContradiction (by assumption)
  · intro h
    contradiction

def degreeGateFill (A : List (Edge×Offer)) (s : DegreeGateCoverChart) : DegreeGateCoverChart :=
  A.foldl (fun u t=>degreeGateEnsure u t.1 t.2) s

theorem degree_gate_fill_extends (A : List (Edge×Offer)) (s : DegreeGateCoverChart) :
    DegreeGateExtends s (degreeGateFill A s) := by
  induction A generalizing s with
  | nil => exact DegreeGateExtends.refl _
  | cons t A ih => exact (degree_gate_ensure_extends s t.1 t.2).trans (ih _)

theorem degree_gate_fill_full (A : List (Edge×Offer)) (s : DegreeGateCoverChart)
    (e : Edge) (he : e∈s.graph) (T : Offer) (hA : (e,T)∈A) :
    degreeGateFullAt (degreeGateFill A s) T e := by
  induction A generalizing s with
  | nil => simp at hA
  | cons t A ih =>
    rcases List.mem_cons.mp hA with h|h
    · subst t
      exact (degree_gate_fill_extends A (degreeGateEnsure s e T)).full e
        ((degree_gate_ensure_extends s e T).sub e he) T (degree_gate_ensure_full s e he T)
    · exact ih _ ((degree_gate_ensure_extends s t.1 t.2).sub e he) h

def degreeGateLayer (T : Finset Offer) (s : DegreeGateCoverChart) : DegreeGateCoverChart :=
  degreeGateFill (s.graph.flatMap fun e=>T.toList.map fun t=>(e,t)) s

theorem degree_gate_layer_extends (T : Finset Offer) (s : DegreeGateCoverChart) :
    DegreeGateExtends s (degreeGateLayer T s) := degree_gate_fill_extends _ _

theorem degree_gate_layer_full (T : Finset Offer) (s : DegreeGateCoverChart)
    (r : Edge) (hr : r∈s.graph) (t : Offer) (ht : t∈T) : degreeGateFullAt (degreeGateLayer T s) t r := by
  apply degree_gate_fill_full _ s r hr t
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨t,mem_toList.mpr ht,rfl⟩⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

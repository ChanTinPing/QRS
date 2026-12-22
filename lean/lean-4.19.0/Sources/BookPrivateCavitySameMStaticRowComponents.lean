module

public import BookPrivateCavitySameMStaticRetainedRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rowXorNeighbors (A : V→V→Bool) (X : RowState V) (x : V) : Finset V := by
  classical exact if rowExclusive X x then Finset.univ.filter (fun y=>rowExclusive X y ∧ A x y=true) else ∅

omit [DecidableEq V] in
theorem mem_rowXorNeighbors (A : V→V→Bool) (X : RowState V) (x y : V) :
    y∈rowXorNeighbors A X x ↔ rowExclusive X x ∧ rowExclusive X y ∧ A x y=true := by
  by_cases h : rowExclusive X x <;> simp [rowXorNeighbors,h]

def neighborSimpleGraph (N : V→Finset V) (hSym : ∀ x y,y∈N x→x∈N y)
    (hLoop : ∀ x,x∉N x) : SimpleGraph V where
  Adj := fun x y=>y∈N x
  symm := ⟨fun _ _ h => hSym _ _ h⟩
  loopless := ⟨hLoop⟩

noncomputable def neighborComponent (N : V→Finset V) (hSym : ∀ x y,y∈N x→x∈N y)
    (hLoop : ∀ x,x∉N x) : V→V :=
  fun x=>(neighborSimpleGraph N hSym hLoop).connectedComponentMk x |>.out

omit [Fintype V] [DecidableEq V] in
theorem neighborComponent_iff (N : V→Finset V)
    (hSym : ∀ x y,y∈N x→x∈N y) (hLoop : ∀ x,x∉N x) (x y : V) :
    neighborComponent N hSym hLoop x=neighborComponent N hSym hLoop y ↔
      (neighborSimpleGraph N hSym hLoop).Reachable x y := by
  unfold neighborComponent
  rw [←SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    simpa only [SimpleGraph.connectedComponentMk,Quot.out_eq] using
      congrArg (fun z : V=>(neighborSimpleGraph N hSym hLoop).connectedComponentMk z) h
  · exact congrArg Quot.out

omit [Fintype V] [DecidableEq V] in
theorem graphSupport_is_hostWalk (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,G.Adj x y→y∈N x) {x y : V} (p : G.Walk x y) :
    IsHostWalkFrom N p.length x p.support := by
  induction p with
  | nil => exact .zero _
  | cons h q ih => exact .next (hAdj _ _ h) ih

omit [Fintype V] [DecidableEq V] in
theorem no_long_walk_gives_short_path (N : V→Finset V)
    (hSym : ∀ x y,y∈N x→x∈N y) (hLoop : ∀ x,x∉N x) (K : ℕ)
    (hNo : ∀ x w,IsHostWalkFrom N (K+1) x w→¬w.Nodup)
    (x y : V) (hC : neighborComponent N hSym hLoop x=neighborComponent N hSym hLoop y) :
    ∃ k≤K,∃ w,IsHostWalkFrom N k x w ∧ w.Nodup ∧ w.getLastD x=y := by
  obtain ⟨p,hp⟩ := ((neighborComponent_iff N hSym hLoop x y).mp hC).exists_isPath
  have hW := graphSupport_is_hostWalk _ N (fun _ _ h=>h) p
  have hn := (SimpleGraph.Walk.isPath_def p).mp hp
  have hK : p.length≤K := by
    by_contra! h
    obtain ⟨w,hw,hwP⟩ := hostWalk_prefix_length N hW (K+1) h
    exact hNo _ _ hw (hwP.sublist.nodup hn)
  exact ⟨p.length,hK,p.support,hW,hn,graphWalk_support_last _ p x⟩

end JSP960.BookPrivateCavity.SameM

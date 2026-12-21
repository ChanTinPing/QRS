module

public import BookPrivateCavitySameMStaticActualComponents
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem physicalXorWalk_as_hostWalk (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) {x y : V}
    (p : (physicalXorGraph A u v hSym hLoop).Walk x y) :
    IsHostWalkFrom (xorNeighborhood A u v) p.length x p.support := by
  induction p with
  | nil => exact .zero _
  | cons h p ih => exact .next h ih

omit [Fintype V] [DecidableEq V] in
theorem graphWalk_support_last (G : SimpleGraph V) {x y : V}
    (p : G.Walk x y) (a : V) : p.support.getLastD a=y := by
  induction p with
  | nil => rfl
  | @cons z _ _ _ q ih =>
    rw [SimpleGraph.Walk.support_cons,List.getLastD_cons]
    have h : q.support.getLastD z = q.support.getLastD a := by
      cases q <;> rfl
    exact h.trans ih

theorem physicalXorComp_has_list_path (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (x y : V) (hNe : x≠y)
    (hComp : physicalXorComp A u v hSym hLoop x=physicalXorComp A u v hSym hLoop y) :
    ∃ k,1≤k ∧ k<Fintype.card V ∧ ∃ w∈allSimpleXorPaths A u v k,xorEndpoints u v ⟨k,w⟩=(x,y) := by
  obtain ⟨p,hp⟩ := ((physicalXorComp_iff A u v hSym hLoop x y).mp hComp).exists_isPath
  have hW := physicalXorWalk_as_hostWalk A u v hSym hLoop p
  have hN := (SimpleGraph.Walk.isPath_def p).mp hp
  have hK : 1≤p.length := by cases p with
    | nil => exact (hNe rfl).elim
    | cons _ _ => simp
  have hc : p.support.toFinset.card≤Fintype.card V :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [List.toFinset_card_of_nodup hN,SimpleGraph.Walk.length_support] at hc
  refine ⟨p.length,hK,by omega,p.support,(physicalXorPath_mem A u v _ _).mpr ⟨⟨x,hW⟩,hN⟩,?_⟩
  exact Prod.ext (hostWalk_first _ _ x _ hW u) (graphWalk_support_last _ p v)

end JSP960.BookPrivateCavity.SameM

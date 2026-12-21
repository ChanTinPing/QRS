module

public import BookJointSurvivalAssayPorts
@[expose] public section

/-! Realize the disjoint port descriptions for native paired chain
checks and for complete untouched seed-root checks. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open Timeline JSP960.BookSingleSurvival.Actual
noncomputable section

def BirthLog.pairPortSpec {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (i j : Fin m) (b d : Bool)
    (hStep : (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks) : PortSpec L marks := by
  let T := L.asResourceForest
  let e := L.bornEdge i b
  let f := L.bornEdge j d
  have hDep := (T.chainUp_iff marks e f).mp hStep.2.2
  have hfR := (T.mem_chainNodes_iff marks f |>.mp hStep.1).1
  have heR := (T.mem_chainNodes_iff marks e |>.mp hStep.2.1).1
  have hOther := L.other_spoke_not_retained marks hfR hTw
  refine {
    focus := {L.bornEdge j false,L.bornEdge j true}
    focusWithin := ?_
    chosen := fun _ => some e
    coreChoice := ?_
    outsideStart := ?_
  }
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact L.ordinaryWithin (L.bornEdge_ordinary j false)
    · exact L.ordinaryWithin (L.bornEdge_ordinary j true)
  · intro x hx hRet
    have hEq : x = f := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      cases d <;> rcases hx with rfl | rfl
      · rfl
      · exact (hOther hRet).elim
      · exact (hOther hRet).elim
      · rfl
    subst x
    refine ⟨e,heR,hDep.1,rfl,?_⟩
    intro y hy hY
    by_contra hD
    exact hDep.2 (T.two_retained_children_cut marks heR hy hDep.1 hY (Ne.symm hD))
  · intro x hx hOff
    apply Or.inr
    have hf : f ∈ ({L.bornEdge j false,L.bornEdge j true} : Finset Edge) := by
      cases d <;> simp [f]
    refine ⟨f,hf,hfR,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hs | hs
    · exact ⟨j,false,d,hs,rfl⟩
    · exact ⟨j,true,d,hs,rfl⟩

@[simp] theorem BirthLog.pairPortSpec_focus {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (i j : Fin m) (b d : Bool)
    (hStep : (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks) :
    (L.pairPortSpec marks i j b d hStep hTw).focus = {L.bornEdge j false,L.bornEdge j true} := rfl

@[simp] theorem BirthLog.pairPortSpec_chosen {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (i j : Fin m) (b d : Bool)
    (hStep : (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks) (p : Edge) :
    (L.pairPortSpec marks i j b d hStep hTw).chosen p = some (L.bornEdge i b) := rfl

def BirthLog.seedPortSpec {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (e : Edge) (hSeed : e ∈ L.seed) (hOff : e ∉ L.asResourceForest.retain marks) :
    PortSpec L marks where
  focus := {e}
  focusWithin := Finset.singleton_subset_iff.mpr (L.ordinaryWithin (Finset.mem_union_left _ hSeed))
  chosen := fun _ => none
  coreChoice := fun x hx hR => by
    obtain rfl := Finset.mem_singleton.mp hx
    exact (hOff hR).elim
  outsideStart := fun x hx _ => by
    obtain rfl := Finset.mem_singleton.mp hx
    exact Or.inl (L.seed_is_root hSeed)

theorem BirthLog.distinct_birth_pairs_disjoint {m : ℕ} (L : BirthLog m) {i j : Fin m}
    (hne : i ≠ j) :
    Disjoint ({L.bornEdge i false,L.bornEdge i true} : Finset Edge)
      ({L.bornEdge j false,L.bornEdge j true} : Finset Edge) := by
  apply Finset.disjoint_left.mpr
  intro e hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  have hNo (a b : Bool) (h : L.bornEdge i a = L.bornEdge j b) : False := by
    have hEq : (i,a) = (j,b) := L.birth_code_injective h
    exact hne (congrArg Prod.fst hEq)
  rcases hx with h | h <;> rcases hy with h' | h' <;> exact hNo _ _ (h.symm.trans h')

theorem BirthLog.seed_pair_focus_disjoint {m : ℕ} (L : BirthLog m)
    {e : Edge} (he : e ∈ L.seed) (i : Fin m) :
    Disjoint ({e} : Finset Edge) ({L.bornEdge i false,L.bornEdge i true} : Finset Edge) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hh := Finset.mem_singleton.mp hx
  subst x
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with hy | hy
  · exact L.bornEdge_not_seed i false (hy ▸ he)
  · exact L.bornEdge_not_seed i true (hy ▸ he)

end
end JSP960.BookJointSurvival

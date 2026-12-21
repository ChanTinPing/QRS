module

public import BookPrivateCavitySameMStaticDroppedPayoff
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V : Type*}

def rootOutside (w : (I×Bool)↪V) := {v : V // v∉Set.range w}

variable [Fintype I]

noncomputable def rootBlockHostEquiv (w : (I×Bool)↪V) :
    (Sum (I×Bool) (rootOutside w)) ≃ V := by
  classical
  exact (Equiv.sumCongr w.toEquivRange (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range w))

theorem rootBlockHostEquiv_apply_root (w : (I×Bool)↪V) (i : I) (b : Bool) :
    rootBlockHostEquiv w (Sum.inl (i,b))=w (i,b) := by
  classical
  rfl

theorem rootBlockHostEquiv_apply_outside (w : (I×Bool)↪V) (x : rootOutside w) :
    rootBlockHostEquiv w (Sum.inr x)=x.1 := by
  classical
  rfl

def blockRow (A : V→V→Bool) (w : (I×Bool)↪V) (i : I) (b : Bool) (x : rootOutside w) : Bool :=
  A (w (i,b)) x.1

def blockExterior (A : V→V→Bool) (w : (I×Bool)↪V) (x y : rootOutside w) : Bool :=
  A x.1 y.1

/-- A literal terminal graph with no edges in the sampled root block is exactly the
multi-root graph (up to the canonical bijection), not a new conditional model. -/
theorem emptyRootBlock_exact (A : V→V→Bool) (w : (I×Bool)↪V)
    (hSym : ∀ x y,A x y=A y x) (hEmpty : ∀ i j,A (w i) (w j)=false) :
    (fun x y=>A (rootBlockHostEquiv w x) (rootBlockHostEquiv w y))=
      multiRootGraph (blockExterior A w) (blockRow A w) := by
  funext x y
  rcases x with ⟨i,b⟩|x <;> rcases y with ⟨j,c⟩|y
  · simp [rootBlockHostEquiv_apply_root,multiRootGraph,hEmpty]
  · simp [rootBlockHostEquiv_apply_root,rootBlockHostEquiv_apply_outside,multiRootGraph,blockRow]
  · simp [rootBlockHostEquiv_apply_root,rootBlockHostEquiv_apply_outside,multiRootGraph,blockRow,hSym]
  · simp [rootBlockHostEquiv_apply_outside,multiRootGraph,blockExterior]

end JSP960.BookPrivateCavity.SameM

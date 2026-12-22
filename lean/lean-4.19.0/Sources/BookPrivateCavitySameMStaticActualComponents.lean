module

public import BookPrivateCavitySameMStaticPathTail
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalXorGraph (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) : SimpleGraph V where
  Adj := fun x y=>y∈xorNeighborhood A u v x
  symm := by
    constructor
    intro x y h
    obtain ⟨hx,hy,hxy⟩ := (xor_neighborhood_mem A u v x y).mp h
    exact (xor_neighborhood_mem A u v y x).mpr ⟨hy,hx,(hSym x y) ▸ hxy⟩
  loopless := by
    constructor
    intro x hx
    exact Bool.false_ne_true ((hLoop x).symm.trans ((xor_neighborhood_mem A u v x x).mp hx).2.2)

noncomputable def physicalXorComp (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) : V→V :=
  fun x=>(physicalXorGraph A u v hSym hLoop).connectedComponentMk x |>.out

omit [DecidableEq V] in
theorem physicalXorComp_iff (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (x y : V) :
    physicalXorComp A u v hSym hLoop x=physicalXorComp A u v hSym hLoop y ↔
      (physicalXorGraph A u v hSym hLoop).Reachable x y := by
  unfold physicalXorComp
  rw [←SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    simpa only [SimpleGraph.connectedComponentMk,Quot.out_eq] using congrArg (fun z : V => (physicalXorGraph A u v hSym hLoop).connectedComponentMk z) h
  · exact congrArg Quot.out

end JSP960.BookPrivateCavity.SameM

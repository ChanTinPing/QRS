module

public import BookPrivateCavitySameMStaticForestMaskGeneral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rowExclusiveSupport (X : RowState V) : Finset V := by
  classical exact Finset.univ.filter (rowExclusive X)

noncomputable def rowMarkedTupleRoster (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (s : ℕ) :
    Finset (Fin s→V×V) := by
  classical
  exact Finset.univ.filter (fun t=>∀ i,t i∈connectedMarkedPairs (rowExclusiveSupport X) (rowXorComp A X hSym hLoop))

theorem rowMarkedTupleRoster_card (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (s : ℕ) :
    ((rowMarkedTupleRoster A X hSym hLoop s).card:ℝ)=
      (restrictedComponentSquareMass (rowExclusiveSupport X) (rowXorComp A X hSym hLoop))^s := by
  classical
  let M := connectedMarkedPairs (rowExclusiveSupport X) (rowXorComp A X hSym hLoop)
  let e : {t // t∈rowMarkedTupleRoster A X hSym hLoop s} ≃ (Fin s→{z // z∈M}) := {
    toFun := fun t i=>⟨t.1 i,(Finset.mem_filter.mp t.2).2 i⟩
    invFun := fun t=>⟨fun i=>(t i).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>(t i).2⟩⟩
    left_inv := by intro t; apply Subtype.ext; rfl
    right_inv := by intro t; funext i; apply Subtype.ext; rfl }
  have h := Fintype.card_congr e
  rw [susceptibility_power_counts_marked_tuples (rowExclusiveSupport X) (rowXorComp A X hSym hLoop) s]
  simpa only [Fintype.card_coe,M] using congrArg (fun x : ℕ=>(x:ℝ)) h

theorem actual_row_marked_mask_witness (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (s K : ℕ)
    (hNo : ∀ x w,IsHostWalkFrom (rowXorNeighbors A X) (K+1) x w→¬w.Nodup)
    (t : Fin s→V×V) (ht : t∈rowMarkedTupleRoster A X hSym hLoop s)
    (uv : Bool) (d parity : ℕ) :
    ∃ E : Finset (Sym2 V),E.card≤2*s*K ∧
      ∀ b : Sym2 V→Bool, (∀ e∈E,b e=false)→X∈cappedRowStates (fullExposedEdges A hSym b) uv d parity→
        t∈frozenMarkedCover (fullExposedEdges A hSym b) s (2*s*K) uv d parity X := by
  classical
  have hT := (Finset.mem_filter.mp ht).2
  have hX (i : Fin s) : rowExclusive X (t i).1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hT i)).1).1).2
  have hC (i : Fin s) : rowXorComp A X hSym hLoop (t i).1=rowXorComp A X hSym hLoop (t i).2 :=
    (Finset.mem_filter.mp (hT i)).2
  obtain ⟨S,hS,ks,hL,hK,ps,hPS,hCoverage,hTip⟩ :=
    rowXor_marked_connected_pairs_have_witness A X hSym hLoop K s hNo t hX hC
  refine ⟨forestFreezeEdges ps,(forestFreezeEdges_card_le _ ks S ps hPS).trans hK,?_⟩
  intro b hMask hx
  apply retained_forest_covered_marks _ s (2*s*K) uv d parity X hx
    (fun x hx=>Bool.noConfusion ((hLoop x).symm.trans (Finset.mem_filter.mp hx).2.1))
    t S ks ps hS hL hK
  · exact retained_forest_exposed_of_sub A hSym b (rowXorNeighbors A X)
      (fun x y h=>(mem_rowXorNeighbors A X x y |>.mp h).2.2) ks S ps hPS hMask
  · exact hTip
  · exact hCoverage

end JSP960.BookPrivateCavity.SameM

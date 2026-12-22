module

public import BookPrivateCavitySameMStaticForestMask
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

def rowExclusive (X : RowState V) (x : V) : Prop :=
  (x∈X.1 ∧ x∉X.2) ∨ (x∈X.2 ∧ x∉X.1)

/-- For an actual feasible completion whose exclusive points contain a frozen forest,
the forest chooses one of the enumerated alternating positive-pin tests. -/
theorem actual_forest_to_alternating_pin
    (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ)
    (S : Finset V) (ps : List (List V))
    (X : RowState V) (hX : X∈cappedRowStates F uv d parity)
    (hTips : ∀ x∈forestTouched S ps,rowExclusive X x)
    (hLoop : ∀ x,Sym2.mk.uncurry (x,x)∉F) :
    ∃ c∈forestColourRoster (frozenNeighborhood F) S ps,
      X∈cappedPinnedRows F uv d parity (forestPins S ps c) := by
  classical
  let T := forestTouched S ps
  let c : V→Bool := fun x=>decide (x∈T ∧ x∈X.1)
  have hOK : twoRowsOkay F X.1 X.2 uv := by
    unfold cappedRowStates at hX
    exact (Finset.mem_filter.mp hX).2.1
  have hDis := hOK.1
  refine ⟨c,?_,?_⟩
  · unfold forestColourRoster
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,fun x hx=>by simp [c,hx,T]⟩
    intro x hx y hy hF hh
    have hedge : Sym2.mk.uncurry (x,y)∈F := (Finset.mem_filter.mp hF).2
    have hxy : x≠y := fun he=>hLoop x (he ▸ hedge)
    rcases hTips x hx with ⟨hL,hR⟩|⟨hL,hR⟩ <;>
      rcases hTips y hy with ⟨hL',hR'⟩|⟨hL',hR'⟩
    · exact Finset.disjoint_left.mp hDis hedge (Finset.mem_union_left _
        ((rowForbidden_mk X.1 x y).mpr ⟨hL,hL',hxy⟩))
    · simp [c,T,hx,hy,hL,hR'] at hh
    · simp [c,T,hx,hy,hR,hL'] at hh
    · exact Finset.disjoint_left.mp hDis hedge (Finset.mem_union_right _
        ((rowForbidden_mk X.2 x y).mpr ⟨hL,hL',hxy⟩))
  · unfold cappedPinnedRows forestPins
    apply Finset.mem_filter.mpr
    refine ⟨hX,?_,?_⟩
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact (of_decide_eq_true h).2
    · intro x hx
      obtain ⟨hT,h⟩ := Finset.mem_filter.mp hx
      rcases hTips x hT with ⟨hL,_⟩|⟨hR,_⟩
      · simp [c,T,hT,hL] at h
      · exact hR

end JSP960.BookPrivateCavity.SameM

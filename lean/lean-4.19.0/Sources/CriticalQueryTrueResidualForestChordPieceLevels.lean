module

public import CriticalQueryTrueResidualForestChordActualCutOrdered
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- Several different pieces may be revealed in increasing levels. One
parent edge per nonroot piece can be selected, and any within-piece
test is also legal when it increases the secondary key. -/
theorem forest_chord_order_piece_levels (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (a : V→Option V) (level tie : V→ℕ)
    (htie : ∀ j∈T,∀ i,C.parent j=some i → tie i<tie j)
    (hTag : ∀ j∈T,∀ i∈T,a j=some i →
      let ci := level (forestChartRoot C rank i)
      let cj := level (forestChartRoot C rank j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j)) :
    ∃ L : List V,L.Nodup ∧ L.toFinset=T ∧
      L.Pairwise (fun i j=>j≠i ∧ C.parent j≠some i ∧ a j≠some i) := by
  classical
  let K := T.sup tie + 1
  let key := fun i => level (forestChartRoot C rank i)*K+tie i
  apply forest_chord_order_of_key C T a key
  · intro j hj i hi hp
    have he := forest_chart_parent_same_piece C H T rank hC j hj i hp
    have ht := htie j hj i hp
    unfold key
    rw [he]
    omega
  · intro j hj i hi he
    have hwi : tie i<K := Nat.lt_succ_of_le (le_sup (f:=tie) hi)
    unfold key
    rcases hTag j hj i hi he with h|⟨h,ht⟩
    · have hm : (level (forestChartRoot C rank i)+1)*K ≤
        level (forestChartRoot C rank j)*K := Nat.mul_le_mul_right K h
      rw [Nat.add_mul,one_mul] at hm
      omega
    · rw [h]
      omega

/-- For an internal chord, the deeper endpoint is read later. Ties in
depth are broken in favor of the chosen endpoint and do not invalidate
any genuine parent requirement. -/
theorem forest_internal_chord_tie (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (x y : V)
    (hxy : x≠y) (hr : rank x≤rank y) :
    ∃ tie : V→ℕ, (∀ j∈T,∀ i,C.parent j=some i → tie i<tie j) ∧ tie x<tie y := by
  classical
  let tie := fun v=>2*rank v+(if v=y then 1 else 0)
  refine ⟨tie,?_,?_⟩
  · intro j hj i hp
    have hh := (hC.1 j hj i hp).2
    unfold tie
    split <;> split <;> omega
  · simp only [tie,hxy,ite_false,ite_true]
    omega
end
end JSP960.CriticalQuery.FixedSample

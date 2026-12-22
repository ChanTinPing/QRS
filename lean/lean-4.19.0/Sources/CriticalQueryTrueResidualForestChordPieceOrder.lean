module

public import CriticalQueryTrueResidualForestChordExpandedRoots
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- Integrations are listed backwards (latest read first). A strict key
for both parent links and selected opposite endpoints constructs the
required predictor-measurable read schedule. -/
theorem forest_chord_order_of_key (C : ForestMarkedChart V X) (T : Finset V)
    (a : V→Option V) (key : V→ℕ)
    (hPar : ∀ j∈T,∀ i∈T,C.parent j=some i → key i<key j)
    (hTag : ∀ j∈T,∀ i∈T,a j=some i → key i<key j) :
    ∃ L : List V,L.Nodup ∧ L.toFinset=T ∧
      L.Pairwise (fun i j=>j≠i ∧ C.parent j≠some i ∧ a j≠some i) := by
  classical
  let le : V→V→Bool := fun i j=>decide (key j≤key i)
  let L := T.toList.mergeSort le
  have hP := List.mergeSort_perm T.toList le
  have hL : L.toFinset=T := (List.toFinset_eq_of_perm _ _ hP).trans (toList_toFinset _)
  have hN : L.Nodup := hP.nodup_iff.mpr T.nodup_toList
  have hS : L.Pairwise (fun i j=>le i j) := by
    apply List.pairwise_mergeSort (le:=le)
    · intro i j k hi hj
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true hj) (of_decide_eq_true hi))
    · intro i j
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
  refine ⟨L,hN,hL,?_⟩
  apply (List.Pairwise.and_mem.mp (hN.and hS)).imp
  intro i j h
  obtain ⟨hi,hj,hn,hk⟩:=h
  have hi' : i∈T := hL ▸ List.mem_toFinset.mpr hi
  have hj' : j∈T := hL ▸ List.mem_toFinset.mpr hj
  have hk' : key j≤key i := of_decide_eq_true hk
  exact ⟨hn.symm,fun h=>not_lt_of_ge hk' (hPar j hj' i hi' h),
    fun h=>not_lt_of_ge hk' (hTag j hj' i hi' h)⟩

/-- One chosen piece is exposed first. Every selected cross-piece
test is subsequently legal if its opposite endpoint is in that
piece and its test position is outside it. -/
theorem forest_chord_order_first_piece (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (a : V→Option V) (first : V)
    (hTag : ∀ j∈T,∀ i∈T,a j=some i →
      forestChartRoot C rank i=first ∧ forestChartRoot C rank j≠first) :
    ∃ L : List V,L.Nodup ∧ L.toFinset=T ∧
      L.Pairwise (fun i j=>j≠i ∧ C.parent j≠some i ∧ a j≠some i) := by
  classical
  let K := T.sup rank + 1
  let key := fun i=> if forestChartRoot C rank i=first then rank i else K+rank i
  apply forest_chord_order_of_key C T a key
  · intro j hj i hi he
    have hr := (hC.1 j hj i he).2
    have hE := forest_chart_parent_same_piece C H T rank hC j hj i he
    simp only [key,hE]
    split <;> omega
  · intro j hj i hi he
    obtain ⟨hr,hs⟩:=hTag j hj i hi he
    have hMax : rank i≤T.sup rank := le_sup (f:=rank) hi
    simp only [key,hr,ite_true,hs,ite_false,K]
    omega
end
end JSP960.CriticalQuery.FixedSample

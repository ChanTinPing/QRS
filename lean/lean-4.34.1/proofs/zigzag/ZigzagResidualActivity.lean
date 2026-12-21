module

public import ZigzagSparsePlacementMain
@[expose] public section

/-! Uniform control of the residual activity and its exact size-two
constant. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

theorem placement_capacities_total (V : Finset X) (P : Finset (Finset X))
    (sub : ∀ D ∈ P, D ⊆ V) (dis : (P : Set (Finset X)).PairwiseDisjoint id) :
    ∑ D : P, D.val.card ≤ V.card := by
  have h : P.biUnion id ⊆ V := biUnion_subset.mpr sub
  have c := card_le_card h
  rw [card_biUnion dis] at c
  change ∑ D ∈ P, D.card ≤ V.card at c
  simpa only [← sum_attach P Finset.card,attach_eq_univ] using c

set_option maxHeartbeats 650000 in
theorem residualActivity_le (V : Finset X) (rows cols : Finset (Finset X)) {b : ℕ}
    (hb : 3 ≤ b) (hv : b < V.card) (rSub : ∀ D ∈ rows, D ⊆ V) (cSub : ∀ D ∈ cols, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (rDis : (rows : Set (Finset X)).PairwiseDisjoint id)
    (cDis : (cols : Set (Finset X)).PairwiseDisjoint id) :
    residualActivity V rows cols b ≤
      2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2 +
        ∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j := by
  let row (c : rows) := c.val
  let column (c : cols) := c.val
  let C := cellCatalogue (J:=cols) V row
  let F (c : CellWitness rows cols X) := cellActivity V column overlapWeight c
  let size (c : CellWitness rows cols X) := (cellVertices c).card
  have sumSizes := sum_fiberwise_of_maps_to (s:=C.filter (fun c => size c < b)) (t:=Ico 2 b)
    (g:=size) (fun c hc =>
      mem_Ico.mpr ⟨((cellCatalogue_mem V row c).mp (mem_filter.mp hc).1).2,(mem_filter.mp hc).2⟩) F
  have filterEq (j : ℕ) (hj : j ∈ Ico 2 b) :
      (C.filter (fun c => size c < b)).filter (fun c => size c = j) =
        C.filter (fun c => size c = j) := by
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ (mem_Ico.mp hj).2⟩,h.2⟩⟩
  rw [sum_congr rfl (fun j hj => congrArg (fun D => ∑ c ∈ D, F c) (filterEq j hj))] at sumSizes
  change (∑ j ∈ Ico 2 b, ∑ c ∈ C.filter (fun c => size c = j), F c) =
    residualActivity V rows cols b at sumSizes
  have sI : Ico 2 b = insert 2 (Ico 3 b) := by
    ext j
    simp only [mem_Ico,mem_insert]
    omega
  rw [← sumSizes,sI,sum_insert (by simp)]
  refine add_le_add (cellActivity_sum_two V row column).le ?_
  · apply sum_le_sum
    intro j hj
    have Rcap (i : rows) : (row i ∩ V).card ≤ b :=
      (card_le_card inter_subset_left).trans (rCap _ i.property)
    have Rtot : ∑ i : rows, (row i ∩ V).card ≤ V.card := by
      have e (i : rows) : row i ∩ V = row i := inter_eq_left.mpr (rSub _ i.property)
      simpa only [e,row] using placement_capacities_total V rows rSub rDis
    have Ctot : ∑ i : cols, (column i).card ≤ V.card := placement_capacities_total V cols cSub cDis
    rw [show F = cellActivity V column (fun c => (2:ℝ)^((cellVertices c).card.choose 2)-1) by rfl]
    simpa only [C,size,scaledPlacementTerm,one_mul] using
      cellActivity_le_placementTerm V row column (by omega : 0 < b) hv
        (by have := (mem_Ico.mp hj).1; omega : 2 ≤ j) Rcap (fun i => cCap _ i.property)
        Rtot Ctot (fun i => (2:ℝ)^(i.choose 2)-1) (show (0:ℝ) ≤ 1 by norm_num) (by linarith)

theorem residualActivity_window {x b : ℕ → ℕ} {a ε : ℝ}
    (h : Peak x b a) (ha : 1 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (V : Finset X) (rows cols : Finset (Finset X)),
      V.card = x i → (∀ D ∈ rows, D ⊆ V) → (∀ D ∈ cols, D ⊆ V) →
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset X)).PairwiseDisjoint id → (cols : Set (Finset X)).PairwiseDisjoint id →
      residualActivity V rows cols (b i) ≤
        2*(pairRows V (fun j : rows => j.val):ℝ)*(pairColumns (fun j : cols => j.val):ℝ)/(V.card:ℝ)^2 + ε := by
  filter_upwards [peak_geometry h,scaledPlacementTerm_intermediate_window h ha ep] with
    i ⟨_,hb,hl,_,_,_⟩ err V rows cols eq rsub csub rcap ccap rdis cdis
  refine (residualActivity_le V rows cols (by omega) (by omega) rsub csub rcap ccap rdis cdis).trans ?_
  rw [eq]
  exact add_le_add_right err _

end Response.Zigzag.Replica.FibreRepair

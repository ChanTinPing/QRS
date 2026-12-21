module

public import ZigzagCellOccupancyBound
@[expose] public section

/-! Pay the large cells at their own occupancy scale before the
remaining cells. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

def cellSplitPayment (V : Finset X) (big : CellWitness I J X → Prop) (L : ℕ) (c : CellWitness I J X) : ℝ :=
  (((V.card:ℝ)⁻¹)*exp (if big c then (L:ℝ)/V.card else 2))^(cellVertices c).card

set_option maxHeartbeats 750000 in
theorem cellAverage_split_occupancy (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (hx : 0 < V.card) (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c) (big : CellWitness I J X → Prop)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, activeCells V row column σ ⊆ C)
    {L : ℕ} (hL : 1000*L ≤ 255*V.card)
    (occ : ∀ σ ∈ Ω, cellOccupancy ((activeCells V row column σ).filter big) ≤ L) :
    cellAverage V row column w Ω ≤ exp (∑ c ∈ C, w c*cellSlotNumerator column c*cellSplitPayment V big L c) := by
  let d := cellSplitPayment V big L
  have D (c : CellWitness I J X) : 0 ≤ d c := by unfold d cellSplitPayment; positivity
  have main := cellAverage_assignment_bound V row column rdis cdis w d wn D Ω C sub
    (show (0:ℝ) ≤ 1 by norm_num)
  rw [one_mul] at main
  apply main
  intro σ hs A subA
  let x := V.card
  let z := cellOccupancy A
  let a := cellOccupancy (A.filter big)
  let q := (L:ℝ)/x
  have asub : a ≤ cellOccupancy ((activeCells V row column σ).filter big) :=
    cellOccupancy_mono (filter_subset_filter _ subA)
  have al : a ≤ L := asub.trans (occ σ hs)
  have ha : 1000*a ≤ 255*x := (Nat.mul_le_mul_left _ al).trans hL
  have az : a ≤ z := cellOccupancy_mono (filter_subset _ _)
  have zx : z ≤ x := by
    change cellOccupancy A ≤ V.card
    rw [← cellOccupancy_union (show (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices
      from fun p hp r hr hne => activeCells_pairwiseDisjoint V row column rdis cdis σ (subA hp) (subA hr) hne)]
    refine card_le_card (biUnion_subset.mpr fun c hc => ?_)
    exact ((cellCatalogue_mem V row c).mp (mem_filter.mp (subA hc)).1).1.trans inter_subset_right
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have qa : (a:ℝ) ≤ x*q := by
    unfold q
    rw [mul_comm (x:ℝ),div_mul_cancel₀ _ xp.ne']
    exact_mod_cast al
  have first := Slots.small_factor hx (by omega : 2*a ≤ x) qa
  have later := Slots.later ha (show z-a ≤ x-a by omega)
  have fac : ((x:ℝ)*exp (-q))^a*((x:ℝ)*exp (-2))^(z-a) ≤ (x.descFactorial z:ℝ) := by
    refine (mul_le_mul first later (by positivity) (by positivity)).trans_eq ?_
    rw [mul_comm]
    exact_mod_cast Nat.descFactorial_mul_descFactorial (n:=x) az
  have p : (∏ c ∈ A, d c) = (((x:ℝ)⁻¹)*exp q)^a*(((x:ℝ)⁻¹)*exp 2)^(z-a) := by
    have two : cellOccupancy (A.filter (fun c => ¬big c)) = z-a := by
      have h := sum_filter_add_sum_filter_not A big (fun c => (cellVertices c).card)
      change a+cellOccupancy (A.filter (fun c => ¬big c)) = z at h
      omega
    rw [← prod_filter_mul_prod_filter_not A big d]
    have b (c : CellWitness I J X) (hc : c ∈ A.filter big) : d c = (((x:ℝ)⁻¹)*exp q)^(cellVertices c).card := by
      unfold d cellSplitPayment
      rw [ite_eq_left (mem_filter.mp hc).2]
    have s (c : CellWitness I J X) (hc : c ∈ A.filter (fun c => ¬big c)) :
        d c = (((x:ℝ)⁻¹)*exp 2)^(cellVertices c).card := by
      unfold d cellSplitPayment
      rw [ite_eq_right (mem_filter.mp hc).2]
    rw [prod_congr rfl b,prod_congr rfl s,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    change (((x:ℝ)⁻¹)*exp q)^a*(((x:ℝ)⁻¹)*exp 2)^(cellOccupancy (A.filter (fun c => ¬big c))) = _
    rw [two]
  have factorial : ((x-z).factorial:ℝ)*(x.descFactorial z:ℝ) = x.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial zx
  change ((x-z).factorial:ℝ)/(x.factorial:ℝ) ≤ 1*(∏ c ∈ A, d c)
  rw [factorial.symm,div_mul_cancel_left₀ (by positivity),one_mul,p]
  refine (inv_anti₀ (by positivity) fac).trans_eq ?_
  rw [mul_inv,← inv_pow,← inv_pow,mul_inv,mul_inv,← exp_neg,← exp_neg,neg_neg,neg_neg]

end Response.Zigzag.Replica.FibreRepair

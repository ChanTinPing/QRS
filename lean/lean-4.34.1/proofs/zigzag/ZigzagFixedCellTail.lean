module

public import ZigzagFixedCells
public import ZigzagCellSplitDenominator
public import ZigzagActualTopCells
@[expose] public section

/-! The tail of the residual occupancy on a fixed top-cell
assignment. Larger cells are paid with their own denominator scale. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem slotFactorial_split {x a z L : ℕ}
    (hx : 0 < x) (large : 1000*L ≤ 255*x) (al : a ≤ L) (az : a ≤ z) (zx : z ≤ x) :
    ((x-z).factorial:ℝ)/(x.factorial:ℝ) ≤
      (((x:ℝ)⁻¹)*exp ((L:ℝ)/x))^a * (((x:ℝ)⁻¹)*exp 2)^(z-a) := by
  have ha : 1000*a ≤ 255*x := by omega
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  let q := (L:ℝ)/x
  have qa : (a:ℝ) ≤ x*q := by
    unfold q
    rw [mul_comm (x:ℝ),div_mul_cancel₀ _ xp.ne']
    exact_mod_cast al
  have h := mul_le_mul (Slots.small_factor hx (by omega : 2*a ≤ x) qa)
    (Slots.later ha (show z-a ≤ x-a by omega)) (by positivity) (by positivity)
  have den : ((x:ℝ)*exp (-q))^a*((x:ℝ)*exp (-2))^(z-a) ≤ (x.descFactorial z:ℝ) := by
    refine h.trans_eq ?_
    rw [mul_comm]
    exact_mod_cast Nat.descFactorial_mul_descFactorial (n:=x) az
  have fac : ((x-z).factorial:ℝ)*(x.descFactorial z:ℝ) = x.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial zx
  rw [← fac,div_mul_cancel_left₀ (by positivity)]
  refine (inv_anti₀ (by positivity) den).trans_eq ?_
  rw [mul_inv,← inv_pow,← inv_pow,mul_inv,mul_inv,← exp_neg,← exp_neg,neg_neg,neg_neg]

theorem fixedSlots_card_le {X : Type} [DecidableEq X] (V S : Finset X) (τ : Equiv.Perm V) (sv : S ⊆ V) :
    ((univ : Finset (Equiv.Perm V)).filter (fixedSlots V S τ)).card ≤ (V.card-S.card).factorial := by
  let F := (univ : Finset (Equiv.Perm V)).filter (fixedSlots V S τ)
  change F.card ≤ _
  rw [← Fintype.card_coe]
  refine Slots.fixed (fun σ : F => σ.val) Subtype.val_injective sv (fun σ ρ v hv => ?_)
  exact ((mem_filter.mp σ.property).2 v hv).trans ((mem_filter.mp ρ.property).2 v hv).symm

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

def fixedCellPayment (N L : ℕ) (big : CellWitness I J X → Prop) (c : CellWitness I J X) : ℝ :=
  (((N:ℝ)⁻¹)*exp (if big c then (L:ℝ)/N else 2))^(cellVertices c).card

set_option maxHeartbeats 900000 in
theorem fixedCellAverage_split (V S : Finset X) (τ : Equiv.Perm V) (row : I → Finset X) (column : J → Finset X)
    (sv : S ⊆ V) (hx : S.card < V.card)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (keep big : CellWitness I J X → Prop) (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, (activeCells V row column σ).filter keep ⊆ C)
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (sep : ∀ σ ∈ Ω, ∀ c ∈ (activeCells V row column σ).filter keep, Disjoint S (cellVertices c))
    {L : ℕ} (hL : 1000*L ≤ 255*(V.card-S.card))
    (occ : ∀ σ ∈ Ω, cellOccupancy (((activeCells V row column σ).filter keep).filter big) ≤ L) :
    fixedCellAverage V S row column keep w Ω (fun _ => 1) ≤
      exp (∑ c ∈ C, w c*cellSlotNumerator column c*fixedCellPayment (V.card-S.card) L big c) := by
  let N := V.card-S.card
  let d := fixedCellPayment (I:=I) (J:=J) (X:=X) N L big
  have h := fixedCellAverage_bound V S τ row column rdis cdis keep w d wn (fun _ => by unfold d fixedCellPayment; positivity)
    Ω C sub fix sep (fun _ => 1) (fun _ => zero_le_one) (K:=1) (M:=1) zero_le_one zero_le_one
  simp only [one_mul] at h
  refine h ?_ ?_
  · intro σ hs A hA
    let a := cellOccupancy (A.filter big)
    let z := cellOccupancy A
    have az : a ≤ z := cellOccupancy_mono (filter_subset _ _)
    have aL : a ≤ L := (cellOccupancy_mono (filter_subset_filter _ hA)).trans (occ σ hs)
    have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
      fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ
        (mem_filter.mp (hA hp)).1 (mem_filter.mp (hA hq)).1 neq
    have wu : A.biUnion cellVertices ⊆ V := by
      refine biUnion_subset.mpr fun c hc => ?_
      exact ((cellCatalogue_mem V row c).mp (mem_filter.mp (mem_filter.mp (hA hc)).1).1).1.trans inter_subset_right
    have ws : Disjoint S (A.biUnion cellVertices) := by
      refine disjoint_left.mpr fun x hx hw => ?_
      obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp hw
      exact disjoint_left.mp (sep σ hs c (hA hc)) hx hx'
    have zx : z ≤ N := by
      change cellOccupancy A ≤ V.card-S.card
      rw [← card_sdiff_of_subset sv,← cellOccupancy_union dis]
      exact card_le_card (subset_sdiff.mpr ⟨wu,ws.symm⟩)
    have prod : (∏ c ∈ A, d c) = (((N:ℝ)⁻¹)*exp ((L:ℝ)/N))^a*(((N:ℝ)⁻¹)*exp 2)^(z-a) := by
      have second : cellOccupancy (A.filter (fun c => ¬big c)) = z-a := by
        have eq := sum_filter_add_sum_filter_not A big (fun c => (cellVertices c).card)
        change a+cellOccupancy (A.filter (fun c => ¬big c)) = z at eq
        omega
      rw [← prod_filter_mul_prod_filter_not A big d]
      have b (c : CellWitness I J X) (hc : c ∈ A.filter big) :
          d c = (((N:ℝ)⁻¹)*exp ((L:ℝ)/N))^(cellVertices c).card := by
        unfold d fixedCellPayment
        rw [ite_eq_left (mem_filter.mp hc).2]
      have s (c : CellWitness I J X) (hc : c ∈ A.filter (fun c => ¬big c)) :
          d c = (((N:ℝ)⁻¹)*exp 2)^(cellVertices c).card := by
        unfold d fixedCellPayment
        rw [ite_eq_right (mem_filter.mp hc).2]
      rw [prod_congr rfl b,prod_congr rfl s,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
      change (((N:ℝ)⁻¹)*exp ((L:ℝ)/N))^a*(((N:ℝ)⁻¹)*exp 2)^(cellOccupancy (A.filter (fun c => ¬big c))) = _
      rw [second]
    rw [prod]
    exact slotFactorial_split (Nat.sub_pos_of_lt hx) hL aL az zx
  · intro σ hs A hA ρ
    have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
      fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ
        (mem_filter.mp (hA hp)).1 (mem_filter.mp (hA hq)).1 neq
    have wu : A.biUnion cellVertices ⊆ V := by
      refine biUnion_subset.mpr fun c hc => ?_
      exact ((cellCatalogue_mem V row c).mp (mem_filter.mp (mem_filter.mp (hA hc)).1).1).1.trans inter_subset_right
    have ws : Disjoint S (A.biUnion cellVertices) := by
      refine disjoint_left.mpr fun x hx hw => ?_
      obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp hw
      exact disjoint_left.mp (sep σ hs c (hA hc)) hx hx'
    have b := fixedSlots_card_le V (S ∪ A.biUnion cellVertices) ρ (union_subset sv wu)
    rw [card_union_of_disjoint ws,cellOccupancy_union dis,← Nat.sub_sub] at b
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast b

theorem fixedCellAverage_tail (V S : Finset X) (τ : Equiv.Perm V) (row : I → Finset X) (column : J → Finset X)
    (sv : S ⊆ V) (hx : S.card < V.card)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (keep big : CellWitness I J X → Prop) (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, (activeCells V row column σ).filter keep ⊆ C)
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (sep : ∀ σ ∈ Ω, ∀ c ∈ (activeCells V row column σ).filter keep, Disjoint S (cellVertices c))
    {L K : ℕ} (hL : 1000*L ≤ 255*(V.card-S.card))
    (occ : ∀ σ ∈ Ω, cellOccupancy (((activeCells V row column σ).filter keep).filter big) ≤ L)
    (tail : ∀ σ ∈ Ω, K ≤ cellOccupancy ((activeCells V row column σ).filter keep))
    {a : ℝ} (an : 0 ≤ a) :
    fixedCellAverage V S row column keep w Ω (fun _ => 1) ≤
      exp (-a*K+∑ c ∈ C, occupancyChargedWeight w a c*cellSlotNumerator column c*
        fixedCellPayment (V.card-S.card) L big c) := by
  let w' := occupancyChargedWeight w a
  let A (σ : Equiv.Perm V) := (activeCells V row column σ).filter keep
  have bound := fixedCellAverage_split V S τ row column sv hx rdis cdis keep big w'
    (occupancyChargedWeight_nonneg w wn an) Ω C sub fix sep hL occ
  rw [exp_add]
  refine (show fixedCellAverage V S row column keep w Ω (fun _ => 1) ≤
    exp (-a*K)*fixedCellAverage V S row column keep w' Ω (fun _ => 1) from ?_).trans
    (mul_le_mul_of_nonneg_left bound (exp_pos _).le)
  have e (σ : Equiv.Perm V) : (∏ c ∈ A σ, (1+w' c)) =
      exp (a*cellOccupancy (A σ))*(∏ c ∈ A σ, (1+w c)) := by
    unfold w' occupancyChargedWeight cellOccupancy
    simp only [add_comm (1:ℝ),sub_add_cancel,prod_mul_distrib,← exp_sum,← mul_sum,Nat.cast_sum]
  unfold fixedCellAverage
  simp only [one_mul]
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun σ hs => ?_
  change (∏ c ∈ A σ, (1+w c)) ≤ exp (-a*K)*(∏ c ∈ A σ, (1+w' c))
  rw [e,← mul_assoc,← exp_add]
  apply le_mul_of_one_le_left (prod_nonneg fun c _ => by linarith [wn c])
  apply one_le_exp_iff.mpr
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tail σ hs) : (K:ℝ) ≤ cellOccupancy (A σ)) an
  linarith only [h]

end Response.Zigzag.Replica.FibreRepair

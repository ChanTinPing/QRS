module

public import ZigzagSparseCells
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! Counting disjoint recorded cells in the actual permutation model. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

def cellSlotNumerator (column : J → Finset X) (c : CellWitness I J X) : ℝ :=
  ((column (cellColumn c)).card.descFactorial (cellVertices c).card:ℝ)

def cellFit (V : Finset X) (column : J → Finset X) (A : Finset (CellWitness I J X))
    (σ : Equiv.Perm V) : Prop :=
  ∀ c ∈ A, ∀ v ∈ cellVertices c, Slots.move σ v ∈ column (cellColumn c)

theorem cellFit_of_active {V : Finset X} {row : I → Finset X} {column : J → Finset X}
    {σ : Equiv.Perm V} {A : Finset (CellWitness I J X)} (h : A ⊆ activeCells V row column σ) :
    cellFit V column A σ := by
  intro c hc v hv
  exact activeCells_fits h ⟨c,hc⟩ v hv

omit [Fintype I] [Fintype J] in
theorem cellFit_count (V : Finset X) (column : J → Finset X) (A : Finset (CellWitness I J X))
    (sub : ∀ c ∈ A, cellVertices c ⊆ V) (dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices) :
    (((univ : Finset (Equiv.Perm V)).filter (cellFit V column A)).card:ℝ) ≤
      (∏ c ∈ A, cellSlotNumerator column c)*((V.card-cellOccupancy A).factorial:ℝ) := by
  let S (c : A) := cellVertices c.val
  let D (c : A) := column (cellColumn c.val)
  have h := Slots.assignment (V:=V) S D (fun c => sub c.val c.property)
  have C : (univ : Finset (Equiv.Perm V)).filter (cellFit V column A) = univ.filter (Slots.fits (V:=V) S D) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and,cellFit,Slots.fits]
    exact ⟨fun h c => h c.val c.property,fun h c hc => h ⟨c,hc⟩⟩
  have U : (univ : Finset A).biUnion S = A.biUnion cellVertices := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨c,h⟩ => ⟨c.val,c.property,h⟩,fun ⟨c,hc,h⟩ => ⟨⟨c,hc⟩,h⟩⟩
  have e : (∏ c : A, (D c).card.descFactorial (S c).card) =
      ∏ c ∈ A, (column (cellColumn c)).card.descFactorial (cellVertices c).card := by
    exact prod_attach A (fun c => (column (cellColumn c)).card.descFactorial (cellVertices c).card)
  rw [U,cellOccupancy_union dis,e,← C] at h
  unfold cellSlotNumerator
  exact_mod_cast h

def cellActivity (V : Finset X) (column : J → Finset X) (w : CellWitness I J X → ℝ) (c : CellWitness I J X) : ℝ :=
  w c*cellSlotNumerator column c*((V.card:ℝ)⁻¹)^(cellVertices c).card

def cellWeight (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (w : CellWitness I J X → ℝ) (σ : Equiv.Perm V) : ℝ :=
  ∏ c ∈ activeCells V row column σ, (1+w c)

def cellAverage (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (w : CellWitness I J X → ℝ) (Ω : Finset (Equiv.Perm V)) : ℝ :=
  (∑ σ ∈ Ω, cellWeight V row column w σ)/(V.card.factorial:ℝ)

private theorem cellWeight_expand (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (w : CellWitness I J X → ℝ) (σ : Equiv.Perm V) :
    cellWeight V row column w σ =
      ∑ A ∈ (activeCells V row column σ).powerset, ∏ c ∈ A, w c := by
  unfold cellWeight
  simp_rw [add_comm (1:ℝ)]
  rw [prod_add]
  simp only [prod_const_one,mul_one]

set_option maxHeartbeats 750000 in
/-- Every recorded subfamily is counted via its joint slot law. The
weights d may pay a per-cell share of the factorial correction. -/
theorem cellAverage_assignment_bound (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j)) (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (w d : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c) (dn : ∀ c, 0 ≤ d c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X)) (sub : ∀ σ ∈ Ω, activeCells V row column σ ⊆ C)
    {K : ℝ} (Kn : 0 ≤ K)
    (den : ∀ σ ∈ Ω, ∀ A ⊆ activeCells V row column σ,
      ((V.card-cellOccupancy A).factorial:ℝ)/(V.card.factorial:ℝ) ≤ K*(∏ c ∈ A, d c)) :
    cellAverage V row column w Ω ≤ K*exp (∑ c ∈ C, w c*cellSlotNumerator column c*d c) := by
  let F (A : Finset (CellWitness I J X)) := Ω.filter (fun σ => A ⊆ activeCells V row column σ)
  have cardp : 0 < (V.card.factorial:ℝ) := by positivity
  have exact_avg : cellAverage V row column w Ω =
      ∑ A ∈ C.powerset, (∏ c ∈ A, w c)*(F A).card/(V.card.factorial:ℝ) := by
    unfold cellAverage
    simp_rw [cellWeight_expand]
    have e (σ : Equiv.Perm V) (hs : σ ∈ Ω) :
        (∑ A ∈ (activeCells V row column σ).powerset, ∏ c ∈ A, w c) =
          ∑ A ∈ C.powerset, if A ⊆ activeCells V row column σ then ∏ c ∈ A, w c else 0 := by
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h => ⟨h.trans (sub σ hs),h⟩,And.right⟩
    rw [sum_congr rfl e,sum_comm, sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [exact_avg]
  have row_bound (A : Finset (CellWitness I J X)) :
      (∏ c ∈ A, w c)*(F A).card/(V.card.factorial:ℝ) ≤
        K*(∏ c ∈ A, w c*cellSlotNumerator column c*d c) := by
    have bnn (c : CellWitness I J X) : 0 ≤ cellSlotNumerator column c := by unfold cellSlotNumerator; positivity
    by_cases h : (F A).Nonempty
    · obtain ⟨σ,hs⟩ := h
      obtain ⟨ho,subA⟩ := mem_filter.mp hs
      have subs : ∀ c ∈ A, cellVertices c ⊆ V := fun c hc =>
        ((cellCatalogue_mem V row c).mp (mem_filter.mp (subA hc)).1).1.trans inter_subset_right
      have di : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
        fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ (subA hp) (subA hq) neq
      have fit : F A ⊆ univ.filter (cellFit V column A) :=
        fun p hp => mem_filter.mpr ⟨mem_univ _,cellFit_of_active (mem_filter.mp hp).2⟩
      have h := (Nat.cast_le.mpr (card_le_card fit)).trans (cellFit_count V column A subs di)
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h cardp.le) (prod_nonneg fun c _ => wn c)).trans ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (den σ ho A subA)
        (prod_nonneg fun c _ => bnn c)) (prod_nonneg fun c _ => wn c)).trans_eq ?_
      simp_rw [prod_mul_distrib]
      ring
    · rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h),Nat.cast_zero,mul_zero,zero_div]
      exact mul_nonneg Kn (prod_nonneg fun c _ => mul_nonneg (mul_nonneg (wn c) (bnn c)) (dn c))
  refine (sum_le_sum fun A _ => row_bound A).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ Kn
  have expand : (∑ A ∈ C.powerset, ∏ c ∈ A, w c*cellSlotNumerator column c*d c) =
      ∏ c ∈ C, (1+w c*cellSlotNumerator column c*d c) := by
    symm
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  rw [expand,exp_sum]
  exact prod_le_prod₀ (fun c _ => by unfold cellSlotNumerator; positivity [wn c,dn c])
    (fun c _ => by simpa only [add_comm (1:ℝ)] using add_one_le_exp (w c*cellSlotNumerator column c*d c))

end Response.Zigzag.Replica.FibreRepair

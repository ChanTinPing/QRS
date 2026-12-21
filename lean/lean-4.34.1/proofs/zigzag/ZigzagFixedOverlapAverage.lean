module

public import ZigzagFixedCells
public import ZigzagOverlapCellAverage
@[expose] public section

/-! The small-occupancy estimate on a prescribed top-cell
assignment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem slotFactorial_fixed_small {x a z K : ℕ} (hx : 0 < x)
    (half : 2*(a+K) ≤ x) (hz : z ≤ K) :
    ((x-a-z).factorial:ℝ)/((x-a).factorial:ℝ) ≤
      exp (2*((a:ℝ)+K)*K/x)*((x:ℝ)⁻¹)^z := by
  let N := x-a
  have q : 0 < N := by unfold N; omega
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have Np : 0 < (N:ℝ) := by exact_mod_cast q
  have aq : (a:ℝ) ≤ (x:ℝ)/2 := by
    have h : (2:ℝ)*((a:ℝ)+K) ≤ x := by exact_mod_cast half
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have near : (x:ℝ)*exp (-2*a/x) ≤ N := by
    rw [show -2*(a:ℝ)/x = -(2*(a:ℝ)/x) by ring,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have ne : (N:ℝ) = (x:ℝ)-a := Nat.cast_sub (by omega)
    have H := mul_le_mul_of_nonneg_left (add_one_le_exp (2*(a:ℝ)/x)) Np.le
    refine le_trans ?_ H
    rw [ne]
    have e : (2*(a:ℝ)/x+1)*((x:ℝ)-a) =
        ((x:ℝ)+2*a)*((x:ℝ)-a)/x := by field_simp; ring
    rw [mul_comm ((x:ℝ)-a),e]
    apply (le_div_iff₀ xp).mpr
    have ma := mul_le_mul_of_nonneg_left aq (Nat.cast_nonneg (α:=ℝ) a)
    nlinarith only [ma]
  have h := slotFactorial_small_occupancy q (show 2*K ≤ N by unfold N; omega) hz
  refine h.trans ?_
  have bound : (K:ℝ)^2/N ≤ 2*(K:ℝ)^2/x := by
    apply (div_le_div_iff₀ Np xp).mpr
    have n : (x:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show x ≤ 2*N by unfold N; omega)
    nlinarith only [mul_le_mul_of_nonneg_left n (sq_nonneg (K:ℝ))]
  have inv : (N:ℝ)⁻¹ ≤ (x:ℝ)⁻¹*exp (2*(a:ℝ)/x) := by
    refine (inv_anti₀ (show 0 < (x:ℝ)*exp (-2*(a:ℝ)/x) by positivity) near).trans_eq ?_
    rw [mul_inv,← exp_neg]
    congr 2
    ring
  calc
    _ ≤ exp (2*(K:ℝ)^2/x)*(((x:ℝ)⁻¹)*exp (2*(a:ℝ)/x))^z :=
      mul_le_mul (exp_le_exp.mpr bound) (pow_le_pow_left₀ (by positivity) inv z) (by positivity) (by positivity)
    _ = exp (2*(K:ℝ)^2/x+(z:ℝ)*(2*(a:ℝ)/x))*((x:ℝ)⁻¹)^z := by
      rw [mul_pow,← exp_natCast_mul,exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
      have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz : (z:ℝ) ≤ K)
        (show 0 ≤ 2*(a:ℝ)/x by positivity)
      calc
        _ ≤ 2*(K:ℝ)^2/x+(K:ℝ)*(2*(a:ℝ)/x) := add_le_add_right e _
        _ = _ := by ring

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

set_option maxHeartbeats 750000 in
theorem fixedCellAverage_overlap_small (V S B H : Finset X) (τ : Equiv.Perm V)
    (row : I → Finset X) (column : J → Finset X)
    (hx : 0 < V.card) (sv : S ⊆ V) (bv : B ⊆ V) (hv : H ⊆ V)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (keep : CellWitness I J X → Prop) (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, (activeCells V row column σ).filter keep ⊆ C)
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (sep : ∀ σ ∈ Ω, ∀ c ∈ (activeCells V row column σ).filter keep, Disjoint S (cellVertices c))
    {K : ℕ} (hK : 2*(S.card+K) ≤ V.card)
    (occ : ∀ σ ∈ Ω, cellOccupancy ((activeCells V row column σ).filter keep) ≤ K)
    {t : ℝ} (tn : 0 ≤ t) (tl : t ≤ 1) :
    fixedCellAverage V S row column keep w Ω (fun σ => exp (t*slotOverlap V B H σ)) ≤
      exp (∑ c ∈ C, cellActivity V column w c + t*(B.card:ℝ)*H.card/V.card +
        (2*((S.card:ℝ)+K)*K/V.card+3*t*(S.card+K)+t^2*V.card)) := by
  let d (c : CellWitness I J X) := ((V.card:ℝ)⁻¹)^(cellVertices c).card
  let error := 2*((S.card:ℝ)+K)*K/V.card
  let main := t*(B.card:ℝ)*H.card/V.card+3*t*(S.card+K)+t^2*V.card
  have b := fixedCellAverage_bound V S τ row column rdis cdis keep w d wn (fun _ => by unfold d; positivity)
    Ω C sub fix sep (fun σ => exp (t*slotOverlap V B H σ)) (fun _ => (exp_pos _).le)
    (exp_pos error).le (exp_pos main).le
  refine (b ?_ ?_).trans_eq ?_
  · intro σ hs A hA
    have z := (cellOccupancy_mono hA).trans (occ σ hs)
    have e := slotFactorial_fixed_small hx hK z
    simpa only [d,prod_pow_eq_pow_sum,cellOccupancy] using e
  · intro σ hs A hA ρ
    have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
      fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ
        (mem_filter.mp (hA hp)).1 (mem_filter.mp (hA hq)).1 neq
    have di : Disjoint S (A.biUnion cellVertices) := by
      refine disjoint_left.mpr fun x hx hA' => ?_
      obtain ⟨c,hc,h⟩ := mem_biUnion.mp hA'
      exact disjoint_left.mp (sep σ hs c (hA hc)) hx h
    have su : S ∪ A.biUnion cellVertices ⊆ V := by
      apply union_subset sv
      refine biUnion_subset.mpr fun c hc => ?_
      exact ((cellCatalogue_mem V row c).mp (mem_filter.mp (mem_filter.mp (hA hc)).1).1).1.trans inter_subset_right
    have z := (cellOccupancy_mono hA).trans (occ σ hs)
    have half : 2*(S ∪ A.biUnion cellVertices).card ≤ V.card := by
      rw [card_union_of_disjoint di,cellOccupancy_union dis]
      omega
    have bound := fixedSlots_overlap_centered _ _ _ _ ρ hx su bv hv half tn tl
    rw [card_union_of_disjoint di,cellOccupancy_union dis,← Nat.sub_sub,Nat.cast_add] at bound
    refine bound.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
    have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z : (cellOccupancy A:ℝ) ≤ K)
      (show 0 ≤ 3*t by positivity)
    change t*(B.card:ℝ)*H.card/V.card+3*t*(S.card+cellOccupancy A)+t^2*V.card ≤ main
    unfold main
    linarith
  · simp only [← exp_add]
    have e (c : CellWitness I J X) : w c*cellSlotNumerator column c*d c = cellActivity V column w c := rfl
    simp_rw [e]
    unfold error main
    congr 1
    ring

end Response.Zigzag.Replica.FibreRepair

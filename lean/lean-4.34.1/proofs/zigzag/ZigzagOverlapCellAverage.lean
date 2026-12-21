module

public import ZigzagWeightedCells
@[expose] public section

/-! The actual overlap-tilted residual placement average on the
small-occupancy range. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem slotFactorial_small_occupancy {x z K : ℕ} (hx : 0 < x) (hK : 2*K ≤ x) (hz : z ≤ K) :
    ((x-z).factorial:ℝ)/(x.factorial:ℝ) ≤ exp ((K:ℝ)^2/x)*((x:ℝ)⁻¹)^z := by
  let r := (K:ℝ)/x
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have rz : 0 ≤ r := by unfold r; positivity
  have zR : (z:ℝ) ≤ (x:ℝ)*r := by
    unfold r
    rw [mul_comm (x:ℝ),div_mul_cancel₀ _ xp.ne']
    exact_mod_cast hz
  have fac : ((x-z).factorial:ℝ)*(x.descFactorial z:ℝ) = x.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : z ≤ x)
  have den := Slots.small_factor hx (by omega : 2*z ≤ x) zR
  rw [← fac,div_mul_cancel_left₀ (by positivity)]
  calc
    _ ≤ (((x:ℝ)*exp (-r))^z)⁻¹ := inv_anti₀ (by positivity) den
    _ = exp (z*r)*((x:ℝ)⁻¹)^z := by rw [mul_pow,← exp_natCast_mul,mul_inv,← exp_neg]; ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) rz).trans_eq ?_
      unfold r
      ring

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

theorem cellWeightedAverage_overlap_small (V B H : Finset X) (row : I → Finset X) (column : J → Finset X)
    (hx : 0 < V.card) (bv : B ⊆ V) (hv : H ⊆ V)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, activeCells V row column σ ⊆ C)
    {K : ℕ} (hK : 2*K ≤ V.card) (occ : ∀ σ ∈ Ω, cellOccupancy (activeCells V row column σ) ≤ K)
    {t : ℝ} (tn : 0 ≤ t) (tl : t ≤ 1) :
    cellWeightedAverage V row column w Ω (fun σ => exp (t*slotOverlap V B H σ)) ≤
      exp (∑ c ∈ C, cellActivity V column w c + t*(B.card:ℝ)*H.card/V.card + ((K:ℝ)^2/V.card+3*t*K+t^2*V.card)) := by
  let d (c : CellWitness I J X) := ((V.card:ℝ)⁻¹)^(cellVertices c).card
  let error := (K:ℝ)^2/V.card
  let main := t*(B.card:ℝ)*H.card/V.card+3*t*K+t^2*V.card
  have b := cellWeightedAverage_assignment_bound V row column rdis cdis w d wn (fun _ => by unfold d; positivity)
    Ω C sub (fun σ => exp (t*slotOverlap V B H σ)) (fun _ => (exp_pos _).le)
    (exp_pos error).le (exp_pos main).le
  refine (b ?_ ?_).trans_eq ?_
  · intro σ hs A hA
    have z := (cellOccupancy_mono hA).trans (occ σ hs)
    have e := slotFactorial_small_occupancy hx hK z
    simpa only [d,prod_pow_eq_pow_sum,cellOccupancy] using e
  · intro σ hs A hA τ
    have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
      fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ (hA hp) (hA hq) neq
    have sv : A.biUnion cellVertices ⊆ V := by
      refine biUnion_subset.mpr fun c hc => ?_
      exact ((cellCatalogue_mem V row c).mp (mem_filter.mp (hA hc)).1).1.trans inter_subset_right
    have z := (cellOccupancy_mono hA).trans (occ σ hs)
    have half : 2*(A.biUnion cellVertices).card ≤ V.card := by rw [cellOccupancy_union dis]; omega
    have bound := fixedSlots_overlap_centered _ _ _ _ τ hx sv bv hv half tn tl
    rw [cellOccupancy_union dis] at bound
    refine bound.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
    have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z : (cellOccupancy A:ℝ) ≤ K)
      (show 0 ≤ 3*t by positivity)
    change t*(B.card:ℝ)*H.card/V.card+3*t*cellOccupancy A+t^2*V.card ≤ main
    unfold main
    linarith
  · simp only [← exp_add]
    have e (c : CellWitness I J X) : w c*cellSlotNumerator column c*d c = cellActivity V column w c := rfl
    simp_rw [e]
    unfold error main
    congr 1
    ring

end Response.Zigzag.Replica.FibreRepair

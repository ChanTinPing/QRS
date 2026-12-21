module

public import CriticalQueryTrueResidualForestActualHoleRow
public import CriticalQueryTrueResidualForestSliceAzuma
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Exact factorization of any fixed-size event under survival of a
specified row label. The posterior roster is the closed-neighborhood
complement, without drawing independent samples or normalizing a
zero-probability survival event. -/
theorem forest_hole_survivor_slice (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) (hv : v∈R) (k : ℕ) (f : Finset V→ℝ) :
    let U := forestHoleExclusion G R v
    sliceMean R k (fun S=>if v∈residualClosedHole G R S then f S else 0) =
      ((U.card.choose k:ℝ)/(R.card.choose k:ℝ))*sliceMean U k f := by
  classical
  dsimp only
  let U := forestHoleExclusion G R v
  let A := R.powersetCard k
  let B := U.powersetCard k
  have hU : U⊆R := (sdiff_subset : R.erase v \ R.filter (G.Adj v)⊆R.erase v).trans (erase_subset _ _)
  have hFib : A.filter (fun S=>v∈residualClosedHole G R S)=B := by
    ext S
    constructor
    · intro h
      obtain ⟨ha,hv'⟩ := mem_filter.mp h
      obtain ⟨hS,hK⟩ := mem_powersetCard.mp ha
      exact mem_powersetCard.mpr ⟨((forest_in_hole_iff_avoid G R R S hS v).mp hv').2,hK⟩
    · intro h
      obtain ⟨hS,hK⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS.trans hU,hK⟩,
        (forest_in_hole_iff_avoid G R R S (hS.trans hU) v).mpr ⟨hv,hS⟩⟩
  have hCA : A.card=R.card.choose k := card_powersetCard _ _
  have hCB : B.card=U.card.choose k := card_powersetCard _ _
  unfold sliceMean
  change (∑ S∈A,if v∈residualClosedHole G R S then f S else 0)/(A.card:ℝ)=
    ((U.card.choose k:ℝ)/(R.card.choose k:ℝ))*((∑ S∈B,f S)/(B.card:ℝ))
  rw [←sum_filter,hFib,←hCA,←hCB]
  by_cases hBn : B.card=0
  · rw [card_eq_zero.mp hBn]
    simp
  · have hb : ((B.card:ℕ):ℝ)≠0 := by exact_mod_cast hBn
    rw [div_mul_div_comm,mul_comm (B.card:ℝ),mul_div_mul_right _ _ hb]

/-- A true random-hole row, conditional on being present in the hole,
has a two-sided Bernstein-style slice bound using the host codegree
guard. The center is the exact hypergeometric sum, not an ER mean. -/
theorem forest_true_hole_conditioned_row_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) (hv : v∈R) (k B : ℕ)
    (hk : k≤(forestHoleExclusion G R v).card)
    (hB : ∀ z∈R,z≠v → (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B)
    (θ t : ℝ) (hθ : 0≤θ) (hθB : θ*((B:ℝ)+1)≤1) :
    let U := forestHoleExclusion G R v
    let μ := (∑ y∈R.filter (G.Adj v), (((forestHoleExclusion G U y).card.choose k):ℝ)) /
        (U.card.choose k:ℝ)
    sliceMean R k (fun S=>if v∈residualClosedHole G R S then
        (if t≤|((forestHoleRow G R S v).card:ℝ)-μ| then 1 else 0) else 0)≤
      ((U.card.choose k:ℝ)/(R.card.choose k:ℝ)) *
        (2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*t)) := by
  dsimp only
  rw [forest_hole_survivor_slice G R v hv k]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [←forest_hole_row_slice_mean G R (forestHoleExclusion G R v) v k]
  apply forest_slice_exchange_tail k (forestHoleExclusion G R v) hk
    (fun S=>((forestHoleRow G R S v).card:ℝ)) ((B:ℝ)+1) θ t (by positivity) hθ hθB
  intro T x y _ hx hy _ _
  obtain ⟨hxv,hx'⟩ := mem_erase.mp (mem_sdiff.mp hx).1
  obtain ⟨hyv,hy'⟩ := mem_erase.mp (mem_sdiff.mp hy).1
  exact forest_hole_row_swap_lipschitz G R T v x y B (hB x hx' hxv) (hB y hy' hyv)

end
end JSP960.CriticalQuery.FixedSample


module

public import Response.SATGraph.Tiling
public import Response.SATGraph.Transfer
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# Existence of the violation density and recovery from any planting diagonal

There is no restriction on gaps between the sizes on the diagonal. The
infimum below is over genuine finite formula means with an explicit clock
error; it is not the assumed limit of any sequence. We prove the limit
first in the fixed-count model, then transport it with the Poisson clock.
-/

open Filter Real Response.SATModel
open scoped Topology
noncomputable section
namespace Response.SATGraph

def trialPrice (α : ℝ) (b r : ℕ) :=
  fixedMean b r / b + √(α/b + (α - (r:ℝ)/b)^2)

def prices (α : ℝ) : Set ℝ :=
  {x | ∃ b r : ℕ, 0 < b ∧ x = trialPrice α b r}

def minDensity (α : ℝ) := sInf (prices α)

theorem price_upper (α : ℝ) {b r : ℕ} (hb : 0 < b) :
    minDensity α ≤ trialPrice α b r := by
  apply csInf_le _ (show trialPrice α b r ∈ prices α from ⟨b,r,hb,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨n,m,_,rfl⟩
  exact add_nonneg (div_nonneg (fixedMean_nonneg n m) (Nat.cast_nonneg n)) (sqrt_nonneg _)

variable {α : ℝ} {N M : ℕ → ℕ}

/-- This includes arbitrary deterministic approaches to the target density,
not just the nearest integer to `α * n`. -/
theorem fixed_limit (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α)) :
    Tendsto (fun i => fixedMean (N i) (M i)/N i) atTop (𝓝 (minDensity α)) := by
  have big : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h := (tendsto_const_nhds (x := minDensity α)).sub
      (((tendsto_const_nhds (x := α)).div_atTop big).add
        (((tendsto_const_nhds (x := α)).sub hM).pow 2)).sqrt
    rw [sub_self,show (0:ℝ)^2 = 0 by norm_num,add_zero,sqrt_zero,sub_zero] at h
    filter_upwards [h.eventually (lt_mem_nhds hx),hN.eventually (eventually_gt_atTop 0)]
      with i hi hn
    exact lt_of_lt_of_le hi (sub_le_iff_le_add.mpr (price_upper (r := M i) α hn))
  · intro y hy
    have ne : (prices α).Nonempty := ⟨trialPrice α 1 0,1,0,by decide,rfl⟩
    obtain ⟨_,⟨b,r,hb,rfl⟩,hbr⟩ := exists_lt_of_csInf_lt ne hy
    have t := (tendsto_const_nhds (x := fixedMean b r / b)).add
      (((hM.div_const b).add ((hM.sub (tendsto_const_nhds (x := (r:ℝ)/b))).pow 2)).sqrt)
    have u := t.add (((tendsto_const_nhds (x := (b:ℝ))).div_atTop big).mul hM)
    rw [zero_mul,add_zero] at u
    filter_upwards [u.eventually (gt_mem_nhds hbr),hN.eventually (eventually_ge_atTop b)]
      with i hi hn
    exact lt_of_le_of_lt (diameter hb hn _ r) hi

theorem clock_limit (hα : 0 ≤ α) :
    Tendsto (fun n => energy n α) atTop (𝓝 (minDensity α)) := by
  let M (n : ℕ) := ⌊α*(n:ℝ)⌋₊
  have hm : Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
  exact (tendsto_energy_iff (N := id) (M := M) hα tendsto_id hm).mpr
    (fixed_limit tendsto_id hm)

theorem minDensity_nonneg (hα : 0 ≤ α) : 0 ≤ minDensity α := by
  let M (n : ℕ) := ⌊α*(n:ℝ)⌋₊
  have hm : Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
  exact ge_of_tendsto (fixed_limit (N := id) (M := M) tendsto_id hm)
    (Eventually.of_forall fun _ => div_nonneg (fixedMean_nonneg _ _) (Nat.cast_nonneg _))

/-- The remaining hypothesis for (4) is the construction of the planting,
not existence of the thermodynamic limit or a concentration estimate. -/
theorem Planting.graph_bound {Ψ : ℝ} (W : Planting α Ψ) (hα : 0 ≤ α) :
    minDensity α ≤ √(α * Ψ / 2) :=
  W.energy_le hα (clock_limit hα)

theorem Planting.zero_cost (W : Planting α 0) (hα : 0 ≤ α) :
    minDensity α = 0 :=
  le_antisymm (by simpa using W.graph_bound hα) (minDensity_nonneg hα)

theorem Planting.zero_energy (W : Planting α 0) (hα : 0 ≤ α) :
    Tendsto (fun n => energy n α) atTop (𝓝 0) := by
  rw [← W.zero_cost hα]
  exact clock_limit hα

end Response.SATGraph

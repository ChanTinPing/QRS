module

public import SATDotMomentCore
public import SATDotMomentSeries
public import Response.SATModel.Orbit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Connect the inverse-root series to the actual scalar pair law of SAT. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Real Filter Finset
open Response.ER (UnitInterval Law)
open Response.SAT
open scoped Topology

theorem moment_paid_prior (ρ : Law) (j : ℕ) :
    (∫ x, (1-x.val)^j ∂(sourceLaw ρ).toMeasure) = (SATModel.moment ρ j)^2 := by
  change (∫ x : UnitInterval, (1-x.val)^j ∂
    (independent ρ ρ).map (Function.uncurry avoid)) = _
  rw [integral_map_of_stronglyMeasurable avoid_cont.measurable
    (show Continuous (fun x : UnitInterval => (1-x.val)^j) by fun_prop).stronglyMeasurable]
  unfold SATModel.moment independent
  rw [pow_two, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with xy
  change (1-(1-xy.1.val*xy.2.val))^j = xy.1.val^j*xy.2.val^j
  rw [sub_sub_cancel,mul_pow]

def priorTerm (n : ℕ) (u : UnitInterval) : ℝ :=
  halfCoeff n/2 * (1-u.val)^(n+1)

theorem prior_sum (u : UnitInterval) (hu : 0 < u.val) :
    HasSum (fun n => priorTerm n u) ((1-u.val)*rootPrice u) := by
  have hz : 1-u.val ∈ Set.Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr u.property.2,by linarith⟩
  have h := (inverse_root_series hz).mul_left ((1-u.val)/2)
  have he : ((1-u.val)/2)*(√(1-(1-u.val)))⁻¹ = (1-u.val)*rootPrice u := by
    unfold rootPrice
    rw [sub_sub_cancel,mul_inv,div_eq_mul_inv]
    ring
  rw [he] at h
  apply h.congr_fun
  intro n
  unfold priorTerm
  rw [pow_succ]
  ring

theorem priorTerm_nn (n : ℕ) (u : UnitInterval) : 0 ≤ priorTerm n u := by
  unfold priorTerm
  have h₁ := (halfCoeff_mem n).1
  have h₂ : 0 ≤ 1-u.val := sub_nonneg.mpr u.property.2
  positivity

theorem priorHalf_limit {ρ : Law} (hr : Regular ρ) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, halfCoeff n/2*(SATModel.moment ρ (n+1))^2)
      atTop (𝓝 (priorHalf ρ)) := by
  let C := (sourceLaw ρ).toMeasure
  let f := fun (N : ℕ) (u : UnitInterval) => ∑ n ∈ range N, priorTerm n u
  let g := fun u : UnitInterval => (1-u.val)*rootPrice u
  have hI : Integrable g C := root_weighted (root_integrable hr) (by fun_prop) (fun u =>
    ⟨sub_nonneg.mpr u.property.2,sub_le_self _ u.property.1⟩)
  have hpos : ∀ᵐ u ∂C, 0 < u.val := hr.avoid_safe.1
  have hm (N : ℕ) : Measurable (f N) := by unfold f priorTerm; fun_prop
  have hbound N : ∀ᵐ u ∂C, ‖f N u‖ ≤ g u := by
    filter_upwards [hpos] with u hu
    have h := prior_sum u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun n _ => priorTerm_nn n u)]
    exact (h.summable.sum_le_tsum _ (fun n _ => priorTerm_nn n u)).trans_eq h.tsum_eq
  have hlim : ∀ᵐ u ∂C, Tendsto (fun N => f N u) atTop (𝓝 (g u)) := by
    filter_upwards [hpos] with u hu
    exact (prior_sum u hu).tendsto_sum_nat
  have hh := tendsto_integral_of_dominated_convergence g (fun N => (hm N).aestronglyMeasurable) hI hbound hlim
  change Tendsto (fun N => ∫ u, f N u ∂C) atTop (𝓝 (priorHalf ρ)) at hh
  have he (N : ℕ) : (∫ u, f N u ∂C) =
      ∑ n ∈ range N, halfCoeff n/2*(SATModel.moment ρ (n+1))^2 := by
    unfold f
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro n _
      unfold priorTerm
      rw [integral_const_mul,moment_paid_prior]
    · intro n _
      exact compact_int (by unfold priorTerm; fun_prop)
  simpa only [he] using hh

#print axioms moment_paid_prior
#print axioms priorHalf_limit
end Response.SATSign.DotMoment

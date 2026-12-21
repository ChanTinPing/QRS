module

public import Response.SATSign.OrbitBounds
public import Response.SATModel.Orbit
@[expose] public section

namespace Response.SATSign
open Response.ER (Law UnitInterval)
open Response.SATModel (moment invMoment Selected orbit power_budget)
open MeasureTheory Finset Filter
open scoped Topology

theorem moment_antitone (ρ : Law) : Antitone (moment ρ) := by
  intro i j hij
  apply integral_mono
  · exact Response.SAT.compact_int (continuous_subtypeVal.pow _)
  · exact Response.SAT.compact_int (continuous_subtypeVal.pow _)
  · intro x
    exact pow_le_pow_of_le_one x.property.1 x.property.2 hij

/-- Read the same probability law twice: a pointwise squared difference
proves the needed Cauchy--Schwarz relation without constructing a square
root when the starting order is odd. -/
theorem moment_midpoint (ρ : Law) (h j : ℕ) :
    (moment ρ (h+j))^2 ≤ moment ρ h * moment ρ (h+2*j) := by
  let ν := ρ.toMeasure.prod ρ.toMeasure
  let f (a b : ℕ) (p : UnitInterval × UnitInterval) := p.1.val^a * p.2.val^b
  have hi (a b : ℕ) : Integrable (f a b) ν := by
    unfold f
    exact Response.SAT.compact_int (by fun_prop)
  have hm (a b : ℕ) : (∫ p,f a b p ∂ν) = moment ρ a * moment ρ b := by
    unfold f ν moment
    exact integral_prod_mul (μ := ρ.toMeasure) (ν := ρ.toMeasure)
      (fun x : UnitInterval => x.val^a) (fun x : UnitInterval => x.val^b)
  have hh : (∫ p,2*f (h+j) (h+j) p ∂ν) ≤
      ∫ p,f h (h+2*j) p + f (h+2*j) h p ∂ν := by
    apply integral_mono ((hi _ _).const_mul 2) ((hi _ _).add (hi _ _))
    intro p
    change 2*f (h+j) (h+j) p ≤ f h (h+2*j) p + f (h+2*j) h p
    unfold f
    simp only [pow_add,pow_mul]
    have H := mul_nonneg
      (mul_nonneg (pow_nonneg p.1.property.1 h) (pow_nonneg p.2.property.1 h))
      (sq_nonneg (p.1.val^j-p.2.val^j))
    ring_nf at H ⊢
    linarith
  rw [integral_const_mul, integral_add (hi _ _) (hi _ _), hm,hm,hm] at hh
  linarith

theorem moment_zero (ρ : Law) : moment ρ 0 = 1 := by simp [moment]

/-- Actual scalar-law version of the half-tail budget used by the grid
enclosure. Integrability of the selected prior enters only as the
testable upper bound on all its nonnegative partial sums. -/
theorem true_squared_tail {ρ : Law} {B : ℝ}
    (hB : Response.SAT.Regular ρ ∧ invMoment ρ ≤ B) (h : ℕ) :
    Summable (fun j => (moment ρ (h+j+1))^2) ∧
    (∑' j, (moment ρ (h+j+1))^2) ≤
      (moment ρ h)/2 * (B-1-∑ j ∈ range h, moment ρ (j+1)) := by
  have hm := moment_antitone ρ
  have h0 := (Response.SATModel.moment_mem ρ h).1
  have hcs (j : ℕ) : (moment ρ (h+j+1))^2 ≤ moment ρ h * moment ρ (h+2*j+2) := by
    simpa only [show h+(j+1)=h+j+1 by omega,show h+2*(j+1)=h+2*j+2 by omega]
      using moment_midpoint ρ h (j+1)
  have hb := power_budget.mpr hB
  have hprefix (n : ℕ) :
      ∑ j ∈ range (2*n), moment ρ (h+j+1) ≤ B-1-∑ j ∈ range h,moment ρ (j+1) := by
    have hb' := hb (1+h+2*n)
    rw [sum_range_add, sum_range_add, sum_range_one,moment_zero] at hb'
    simp_rw [show ∀ j : ℕ, 1+h+j=h+j+1 by intro; omega, show ∀ j : ℕ, 1+j=j+1 by intro; omega] at hb'
    linarith
  have hsum (n : ℕ) : (∑ j ∈ range n, (moment ρ (h+j+1))^2) ≤
      (moment ρ h)/2 * (B-1-∑ j ∈ range h, moment ρ (j+1)) := by
    have hh := squared_tail_finite h h0 hm hcs n
    have hp := mul_le_mul_of_nonneg_left (hprefix n) h0
    linarith
  have hs := summable_of_sum_range_le (f := fun j => (moment ρ (h+j+1))^2)
    (fun _ => sq_nonneg _) hsum
  exact ⟨hs,hs.tsum_le_of_sum_range_le hsum⟩

def InOrbitLimits (ρ : Law) : Prop :=
  ∀ s ∈ orbitLimits, s.2.Holds orbitScale (moment ρ s.1)

theorem selected_limits {α : ℝ} {ρ : Law} (hs : Selected α ρ)
    (h105 : InOrbitLimits (orbit α 105))
    (hstep : ∀ n ≥ 105, InOrbitLimits (orbit α n) → InOrbitLimits (orbit α (n+1))) :
    InOrbitLimits ρ :=
  eventual_box_limit (u := fun n j => moment (orbit α n) j)
    (m := moment ρ) (n₀ := 105) (d := orbitScale) (xs := orbitLimits) h105 hstep
    (fun s _ => ((Response.SATModel.continuous_moment s.1).continuousAt.tendsto.comp hs))

end Response.SATSign

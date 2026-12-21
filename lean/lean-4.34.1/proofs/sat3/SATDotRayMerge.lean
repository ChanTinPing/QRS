module

public import SATDotRayCharge
@[expose] public section

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open SATSign.Schur hiding coeff
open Observation
open ER (Law UnitInterval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem bin_pow_right (p x r : ℝ) (s : ℕ) :
    binTest p s (fun i => r*(1-x)^i) = r*(1-p*x)^s := by
  induction s generalizing r with
  | zero => simp [binTest,binMass]
  | succ s ih =>
    rw [binTest_step,ih,show (fun i => r*(1-x)^(i+1)) =
      (fun i => (r*(1-x))*(1-x)^i) by funext i;rw [pow_succ]; ring,ih,pow_succ]
    ring

theorem shifted_pow (p x y : ℝ) (s t : ℕ) :
    shift p (fun i j => (1-x)^i*(1-y)^j) s t = (1-p*x)^s * (1-p*y)^t := by
  unfold shift
  simp_rw [bin_pow_right]
  rw [show (fun i => (1-x)^i*(1-p*y)^t) = (fun i => (1-p*y)^t*(1-x)^i)
    by funext i;ring,bin_pow_right,mul_comm]

theorem shiftSub (p : ℝ) (f g : ℕ → ℕ → ℝ) (s t : ℕ) :
    shift p (fun i j => f i j - g i j) s t = shift p f s t - shift p g s t := by
  simp only [shift,binTest,sub_mul,sum_sub_distrib]

theorem shiftCont (f : ℕ → ℕ → ℝ) (s t : ℕ) :
    Continuous (fun p : Input => shift p.1.val f s t) := by
  unfold shift binTest binMass
  fun_prop

theorem shift_int (p : ℝ) (N : ChannelLaw) (s t : ℕ) :
    shift p (fail N) s t =
      ∫ x, (1-p*x.2.val)^s * (1-p*x.1.val)^t ∂N.toMeasure := by
  have hi (i j : ℕ) : Integrable (fun x : Input => (1-x.2.val)^i*(1-x.1.val)^j)
      N.toMeasure := compact_int (by fun_prop)
  simp_rw [←shifted_pow]
  unfold shift binTest fail
  rw [integral_finsetSum _ (by intro i _;exact (integrable_finsetSum _
    (fun j _ => (hi i j).mul_const _)).mul_const _)]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
  simp_rw [integral_mul_const]

theorem merge_fail (A N : ChannelLaw) (h : ∀ᵐ x ∂A.toMeasure, x.2.val = x.1.val) (s t : ℕ) :
    fail (merge A N) s t = ∫ z, shift z.1.val (fail N) s t ∂A.toMeasure := by
  have he : (merge A N).toMeasure = (coupled A N).map (pairWith mult) := rfl
  have hc : Continuous (fun x : Input => (1-x.2.val)^s * (1-x.1.val)^t) := by fun_prop
  rw [fail,he,integral_map (pair_cont mult_cont).measurable.aemeasurable hc.aestronglyMeasurable,
    coupled,integral_prod (fun x : Input × Input => (1-(pairWith mult x).2.val)^s *
      (1-(pairWith mult x).1.val)^t) (compact_int (hc.comp (pair_cont mult_cont)))]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  simp only [shift_int,pairWith,mult,hz]

theorem merge_delta (A M N : ChannelLaw)
    (h : ∀ᵐ x ∂A.toMeasure, x.2.val = x.1.val) (s t : ℕ) :
    propagated M N A s t = ∫ z, shift z.1.val (deltaF M N) s t ∂A.toMeasure := by
  rw [propagated,deltaF,merge_fail _ _ h,merge_fail _ _ h,
    ←integral_sub (compact_int (shiftCont _ _ _)) (compact_int (shiftCont _ _ _))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (shiftSub _ _ _ _ _).symm)

theorem Jensen {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (h : Continuous f) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hx : (0:ℝ) ≤ ∫ x, (f x)^2-2*m*f x+m^2 ∂μ :=
    integral_nonneg (fun x => by change (0:ℝ) ≤ _; nlinarith only [sq_nonneg (f x-m)])
  rw [integral_add (compact_int (by fun_prop)) (integrable_const _),
      integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hx
  unfold m at hx
  linarith only [hx]

#print axioms merge_delta
end Response.SAT.Reflection.Ray

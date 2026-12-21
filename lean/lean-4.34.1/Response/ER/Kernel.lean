module

public import Response.ER.Law
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
open MeasureTheory Real

/-!
ER I, equation (6). Expand the logarithm under an arbitrary product law.
Moment separation follows from uniform polynomial approximation on [0,1].
-/
noncomputable section
namespace Response.ER
open scoped Topology
def moment (P : Law) (n : ℕ) := ∫ u, (1-(u:ℝ))^n ∂P.toMeasure

private def flipU (x : UnitInterval) : UnitInterval :=
  ⟨1-x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

private theorem cflip : Continuous flipU :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _

private theorem poly_integrable (P : Law) (p : Polynomial ℝ) :
    Integrable (fun u : UnitInterval => p.eval (1-u.val)) P.toMeasure :=
  (p.continuous.comp (continuous_const.sub continuous_subtypeVal)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem moment_ext {P Q : Law} (h : ∀ n, moment P n = moment Q n) : P = Q := by
  have poly (p : Polynomial ℝ) :
      (∫ u : UnitInterval, p.eval (1-u.val) ∂P.toMeasure) =
      ∫ u : UnitInterval, p.eval (1-u.val) ∂Q.toMeasure := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, integral_add (poly_integrable _ _) (poly_integrable _ _),hp,hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul]
      exact congrArg (fun x => a * x) (h n)
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(UnitInterval, ℝ) := ⟨fun u => f (flipU u), f.continuous.comp cflip⟩
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 g (ε/2) (by positivity)
  have approx (R : Law) : |(∫ u : UnitInterval, p.eval (1-u.val) ∂R.toMeasure) -
      ∫ u, f u ∂R.toMeasure| ≤ ε/2 := by
    have hf : Integrable (fun u => f u) R.toMeasure := f.continuous.integrable_of_hasCompactSupport (μ := R.toMeasure)
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (poly_integrable R p) hf]
    apply abs_integral_le_integral_abs.trans
    have hb : ∀ u : UnitInterval, |p.eval (1-u.val) - f u| ≤ ε/2 := by
      intro u
      have h' := ((p.toContinuousMapOn (Set.Icc 0 1) - g).norm_coe_le_norm (flipU u)).trans hp.le
      simp only [_root_.sub_apply, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] at h'
      change ‖p.eval (1-u.val) - f (flipU (flipU u))‖ ≤ ε/2 at h'
      rwa [show flipU (flipU u) = u by ext; simp [flipU],Real.norm_eq_abs] at h'
    exact (integral_mono ((poly_integrable R p).sub hf).abs (integrable_const (ε/2)) hb).trans
      (by simp)
  have h₁ := approx P
  have h₂ := approx Q
  rw [poly] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

def energy (k : ℕ) (P Q : Law) :=
  ∫ uv, -log (q k uv.1 uv.2) ∂(P.toMeasure.prod Q.toMeasure)

def coeff (k n : ℕ) : ℝ := (1/(k:ℝ))^(n+1) / (n+1)

private def arg (k : ℕ) (z : UnitInterval × UnitInterval) : ℝ :=
  (1-z.1.val)*(1-z.2.val)/k

private theorem arg_bounds (k : ℕ) (z : UnitInterval × UnitInterval) :
    arg k z ∈ Set.Icc (0:ℝ) (1/k) := by
  have h₁ := sub_nonneg.mpr z.1.property.2
  have h₂ := sub_nonneg.mpr z.2.property.2
  unfold arg
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact (mul_le_of_le_one_left h₂ (sub_le_self _ z.1.property.1)).trans (sub_le_self _ z.2.property.1)

theorem energy_series {k : ℕ} (hk : 2 ≤ k) (P Q : Law) :
    HasSum (fun n => coeff k n * (moment P (n+1) * moment Q (n+1))) (energy k P Q) := by
  let μ := P.toMeasure.prod Q.toMeasure
  let F := fun (n : ℕ) (z : UnitInterval × UnitInterval) => arg k z ^ (n+1) / (n+1:ℝ)
  have hlt : 1 / (k:ℝ) < 1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < k)]; linarith
  have hint (n : ℕ) : Integrable (F n) μ := by
    have hc : Continuous (F n) := by unfold F arg; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : Summable fun n => ∫ z, ‖F n z‖ ∂μ := by
    have hs : Summable (coeff k) :=
      (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ))])).summable
    apply Summable.of_nonneg_of_le _ _ hs
    · intro n; exact integral_nonneg fun z => norm_nonneg _
    · intro n
      apply (integral_mono (hint n).norm (integrable_const (coeff k n)) _).trans
      · simp [μ]
      · intro z
        obtain ⟨h0,h1⟩ := arg_bounds k z
        simp only [F, Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ arg k z ^ (n+1) / (n+1:ℝ))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (by positivity)
  have hs := hasSum_integral_of_summable_integral_norm hint hsum
  have he (z : UnitInterval × UnitInterval) : ∑' n, F n z = -log (q k z.1 z.2) := by
    obtain ⟨h0,h1⟩ := arg_bounds k z
    exact (hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1.trans_lt hlt)).tsum_eq
  simp_rw [he] at hs
  apply hs.congr_fun
  intro n
  have e : F n = fun z : UnitInterval × UnitInterval =>
      coeff k n * ((1-z.1.val)^(n+1) * (1-z.2.val)^(n+1)) := by
    funext z
    simp only [F, arg, coeff, div_pow, mul_pow, one_pow]
    ring
  rw [e,integral_const_mul]
  unfold μ moment
  rw [integral_prod_mul (fun u : UnitInterval => (1-u.val)^(n+1))
    (fun u : UnitInterval => (1-u.val)^(n+1))]

def discrepancy (k : ℕ) (P Q : Law) :=
  energy k P P + energy k Q Q - 2 * energy k P Q

theorem strict_kernel {k : ℕ} (hk : 2 ≤ k) {P Q : Law} (hne : P ≠ Q) :
    0 < discrepancy k P Q := by
  have hs : HasSum (fun n => coeff k n * (moment P (n+1) - moment Q (n+1))^2)
      (discrepancy k P Q) :=
    (((energy_series hk P P).add (energy_series hk Q Q)).sub
      ((energy_series hk P Q).mul_left 2)).congr_fun (fun n => by ring)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc (n : ℕ) : 0 < coeff k n := by unfold coeff; positivity
  by_contra! h
  apply hne
  apply moment_ext
  intro n
  cases n with
  | zero => simp [moment]
  | succ n =>
    have ht := hs.summable.le_tsum n (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))
    rw [hs.tsum_eq] at ht
    by_contra hh
    exact (mul_pos (hc n) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))).not_ge (ht.trans h)
end Response.ER

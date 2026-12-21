module

public import SATEnergyCavityCalibration
public import SATEnergyFiniteHidden
public import SATReverseIndependentSlotLikelihood
public import SATReverseOwnerCost
@[expose] public section

/-! Binary experiments under the unconditioned cavity reference.
Zero priors are real (a leaf need not warn). Replace just the
impossible report kernel by the mixture itself on that null branch. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATGraph
namespace Response.SATModel.ReverseReport.Cavity
open ER
variable {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
  {M : Measure X} {p : X → UnitInterval} {R : X → Bool → ProbabilityMeasure Q}
  {ν : SAT.ChannelLaw} {r : Bool → ProbabilityMeasure Q} {x : UnitInterval}
  {q : Q → UnitInterval}

def wt (x : UnitInterval) (b : Bool) : ℝ := if b then x.val else 1 - x.val

theorem wt_nn (x : UnitInterval) (b : Bool) : 0 ≤ wt x b := by
  cases b
  · exact sub_nonneg.mpr x.property.2
  exact x.property.1

theorem wt_le (x : UnitInterval) (b : Bool) : wt x b ≤ 1 := by
  cases b
  · exact sub_le_self _ x.property.1
  exact x.property.2

theorem wt_meas (b : Bool) : Measurable (fun x : UnitInterval => wt x b) := by
  cases b
  · exact measurable_const.sub measurable_subtypeVal
  exact measurable_subtypeVal

structure Cell (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) (q : Q → UnitInterval) : Prop where
  read : Measurable q
  law : ∀ b S, MeasurableSet S →
    ∫ t in S, wt (q t) b ∂soup x r = wt x b * (r b : Measure Q).real S

theorem wt_integrable (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) (hq : Measurable q)
    (b : Bool) : Integrable (fun t => wt (q t) b) (soup x r) := by
  let _ := soup_prob x r
  refine (integrable_const (1:ℝ)).mono' ((wt_meas b).comp hq).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (wt_nn _ _)]
    exact wt_le _ _

theorem Lift.cell (L : Lift M p R ν) :
    ∀ᵐ z ∂M, Cell (p z) (R z) (L.post z) := by
  filter_upwards [L.bayes] with z h
  have hm : Measurable (L.post z) := L.measurable.comp measurable_prodMk_left
  let _ := soup_prob (p z) (R z)
  have ht (S : Set Q) (hs : MeasurableSet S) :
      (∫ t in S,(L.post z t).val ∂soup (p z) (R z)) =
        (p z).val * (R z true : Measure Q).real S := by
    have h' := congrArg ENNReal.toReal (h S hs)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (p z).property.1] at h'
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun t => (L.post z t).property.1))
      hm.subtypeVal.aestronglyMeasurable]
    exact h'
  refine ⟨hm,fun b S hs => ?_⟩
  cases b
  · have h₁ : Integrable (fun t => (L.post z t).val) (soup (p z) (R z)) :=
      wt_integrable _ _ hm true
    change (∫ t in S,1 - (L.post z t).val ∂soup (p z) (R z)) =
      (1-(p z).val) * (R z false : Measure Q).real S
    rw [integral_sub (integrable_const _) h₁.integrableOn,setIntegral_const,
      smul_eq_mul,mul_one,ht S hs]
    simp only [soup,Measure.real,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (p z).property.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (p z).property.2)]
    ring
  exact ht S hs

def factor (x : UnitInterval) (q : Q → UnitInterval) (b : Bool) (t : Q) :=
  if wt x b = 0 then (1:ℝ) else wt (q t) b / wt x b

def report (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) (b : Bool) : Measure Q :=
  if wt x b = 0 then soup x r else (r b : Measure Q)

instance report_prob (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) (b : Bool) :
    IsProbabilityMeasure (report x r b) := by
  unfold report
  split
  · exact soup_prob _ _
  infer_instance

omit [MeasurableSpace Q] in
theorem factor_nn (x : UnitInterval) (q : Q → UnitInterval) (b : Bool) (t : Q) :
    0 ≤ factor x q b t := by
  unfold factor
  split
  · exact zero_le_one
  exact div_nonneg (wt_nn _ _) (wt_nn _ _)

theorem Cell.density (h : Cell x r q) :
    ChannelDensity (soup x r) (report x r) (factor x q) := by
  let _ := soup_prob x r
  refine ⟨fun b => ae_of_all _ (factor_nn _ _ b),?_,?_⟩
  · intro b
    unfold factor
    by_cases he : wt x b = 0
    · simp only [ite_eq_left he]
      exact integrable_const _
    simp only [ite_eq_right he]
    exact (wt_integrable _ _ h.read b).div_const _
  · intro b S hs
    unfold factor report
    by_cases he : wt x b = 0
    · simp [he]
    simp only [ite_eq_right he]
    rw [integral_div,h.law b S hs,mul_div_cancel_left₀ _ he]

theorem Cell.bayes (h : Cell x r q) : ∀ᵐ t ∂soup x r,∀ b,
    wt x b * factor x q b t = wt (q t) b := by
  refine ae_all_iff.mpr fun b => ?_
  by_cases he : wt x b = 0
  · have hz := h.law b Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ,he,zero_mul] at hz
    have hh := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _
      (fun t => wt_nn (q t) b)) (wt_integrable _ _ h.read b)).mp hz
    filter_upwards [hh] with t ht
    rw [he,zero_mul]
    exact ht.symm
  exact ae_of_all _ fun t => by rw [factor,ite_eq_right he,mul_div_cancel₀ _ he]

#print axioms Lift.cell
#print axioms Cell.density
#print axioms Cell.bayes
end Response.SATModel.ReverseReport.Cavity
end

/-! The price charged by a single cavity component, including the
degenerate case. The Shannon cap uses the *cavity* prior. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open ER
variable {Q : Type} [MeasurableSpace Q] {r : Bool → ProbabilityMeasure Q}
  {x : UnitInterval} {q : Q → UnitInterval}

omit [MeasurableSpace Q] in
theorem factor_cap (x : UnitInterval) (q : Q → UnitInterval) (b : Bool) (t : Q) :
    cash (factor x q b t) ≤ factor x q b t * (-log (wt x b)) := by
  by_cases he : wt x b = 0
  · simp [factor,he,cash]
  by_cases hn : wt (q t) b = 0
  · simp [factor,hn,he,cash]
  apply mul_le_mul_of_nonneg_left _ (factor_nn _ _ _ _)
  rw [factor,ite_eq_right he,Real.log_div hn he]
  linarith only [Real.log_nonpos (wt_nn (q t) b) (wt_le (q t) b)]

theorem Cell.int (h : Cell x r q) (b : Bool) :
    Integrable (fun t => cash (factor x q b t)) (soup x r) := by
  let _ := soup_prob x r
  have hi := h.density.int b
  have hu : 0 ≤ -log (wt x b) := neg_nonneg.mpr (log_nonpos (wt_nn _ _) (wt_le _ _))
  refine ((hi.mul_const (-log (wt x b))).add (integrable_const (1:ℝ))).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h₀ := cash_support (factor_nn x q b t) zero_lt_one
    rw [Real.log_one] at h₀
    simp only [Pi.add_apply]
    linarith only [h₀,factor_nn x q b t,mul_nonneg (factor_nn x q b t) hu]
  exact (factor_cap x q b t).trans (le_add_of_nonneg_right zero_le_one)

def bitCost (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) (q : Q → UnitInterval) (b : Bool) :=
  ∫ t,cash (factor x q b t) ∂soup x r

theorem Cell.cost_range (h : Cell x r q) (b : Bool) :
    0 ≤ bitCost x r q b ∧ bitCost x r q b ≤ -log (wt x b) := by
  let _ := soup_prob x r
  have hi := h.density.int b
  have ho := h.density.integral_one b
  constructor
  · have hc := integral_mono (hi.mul_const (1+log 1)) ((h.int b).add (integrable_const 1))
      (fun t => cash_support (factor_nn x q b t) zero_lt_one)
    simp only [Pi.add_apply,log_one,add_zero,mul_one] at hc
    rw [integral_add (h.int b) (integrable_const _),ho,integral_const] at hc
    unfold bitCost
    simp at hc
    linarith
  · have hc := integral_mono (h.int b) (hi.mul_const _) (factor_cap x q b)
    rw [integral_mul_const,ho,one_mul] at hc
    exact hc

theorem Cell.with_density (h : Cell x r q) (b : Bool) :
    report x r b = (soup x r).withDensity (fun t => ENNReal.ofReal (factor x q b t)) := by
  ext S hS
  rw [withDensity_apply _ hS,
    ←ofReal_integral_eq_lintegral_ofReal (h.density.int b).integrableOn (ae_of_all _ (factor_nn _ _ _)),
    h.density.read b S hS,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {I : Type} [Fintype I] {μ : Measure Q} {P : I → Measure Q} {z : I → Q → ℝ}
theorem ChannelDensity.int_aggregate (h : ChannelDensity μ P z)
    (hc : ∀ i, Integrable (fun t => cash (z i t)) μ) (a : I → ℝ) (ha : ∀ i,0 ≤ a i) :
    Integrable (fun t => cash (∑ i,a i*z i t)) μ := by
  have hi (i : I) : Integrable (fun t => cash (a i * z i t)) μ := by
    simp_rw [scale_cash]
    exact ((hc i).const_mul _).add ((h.int i).const_mul _)
  have hs := (h.weighted ha).cost
  unfold hrow at hs
  exact (hs.add (integrable_finsetSum univ (fun i _ => hi i))).congr (ae_of_all _ fun t => by
    simp only [Pi.add_apply,sub_add_cancel])

#print axioms Cell.cost_range
#print axioms Cell.with_density
#print axioms ChannelDensity.int_aggregate
end Response.SATModel.ReverseReport.Cavity
end

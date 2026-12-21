module

public import SATEnergyWholePalmGoal
@[expose] public section
/-! Finite disintegration of the exact marked-edge law, before either
of the two truncations. Null transitions are never conditioned on. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge
set_option maxHeartbeats 550000
abbrev BareMark := BareTriple × Bool
def bareMarkLaw := clauseBareLaw.prod (probeMeasure fairBitLaw)
def attachBits (x : BareMark) (i : Bool × Bool) : Flag := (x.2,x.1,i)
def flagExpect (f : Flag → ℝ) (x : BareMark) :=
  ∑ i,socketMass x.1 i * f (attachBits x i)
def flagPlus (f : Flag → ℝ≥0∞) (x : BareMark) :=
  ∑ i,ENNReal.ofReal (socketMass x.1 i) * f (attachBits x i)

theorem flag_meas : Measurable flag :=
  measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
    (literalEdgeBits_measurable.comp measurable_fst))

theorem flagPlus_meas {f : Flag → ℝ≥0∞} (hf : Measurable f) :
    Measurable (flagPlus f) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (((measurable_pi_apply i).comp (socketMass_meas.comp measurable_fst)).ennreal_ofReal).mul
    (hf.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))

theorem flag_enn (f : Flag → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂edgeFlags) = ∫⁻ x,flagPlus f x ∂bareMarkLaw := by
  let _ := rootedClause_actual_probability
  rw [edgeFlags,lintegral_map hf flag_meas,lintegral_prod_symm (fun z => f (flag z)) (hf.comp flag_meas).aemeasurable,
      bareMarkLaw,lintegral_prod_symm _ (flagPlus_meas hf).aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [rootedClauseWarningLaw,Measure.lintegral_compProd
    (show Measurable (fun x : LiteralEdgeWorld => f (flag (x,s))) from
     (hf.comp flag_meas).comp (measurable_id.prodMk measurable_const))]
  refine lintegral_congr fun p => ?_
  let r : MarkedTriple → Bool × Bool := fun a => literalEdgeBits (p,a)
  have hr : Measurable r := literalEdgeBits_measurable.comp (measurable_const.prodMk measurable_id)
  have ht (i : Bool × Bool) :
      ((clauseLegalMeasure p).map r) {i} = ENNReal.ofReal (socketMass p i) := by
    rw [Measure.map_apply hr (measurableSet_singleton _),socketMass,Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
    ext a
    simp [r,literalEdgeBits,Prod.ext_iff,variableBitEvent,clauseBitEvent]
  change (∫⁻ a,f (attachBits (p,s) (r a)) ∂clauseLegalMeasure p) = _
  rw [←lintegral_map (measurable_of_countable (fun i => f (attachBits (p,s) i))) hr,
    lintegral_fintype]
  exact sum_congr rfl fun i _ => by rw [ht,mul_comm]

theorem flag_ae {P : Flag → Prop} (hm : MeasurableSet {z | P z})
    (hp : ∀ᵐ z ∂edgeFlags,P z) :
    ∀ᵐ x ∂bareMarkLaw, ∀ i,socketMass x.1 i ≠ 0 → P (attachBits x i) := by
  let f := ({z | P z}ᶜ).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hm.compl
  have hz : (∫⁻ x,flagPlus f x ∂bareMarkLaw) = 0 := by
    rw [←flag_enn f hf]
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
    filter_upwards [hp] with z hz
    simp [f,hz]
  filter_upwards [(lintegral_eq_zero_iff (flagPlus_meas hf)).mp hz] with x hx
  intro i hi
  have ht : 0 < socketMass x.1 i := lt_of_le_of_ne measureReal_nonneg hi.symm
  have h₁ := single_le_sum (f:=fun k => ENNReal.ofReal (socketMass x.1 k) *
    f (attachBits x k)) (fun _ _ => bot_le) (mem_univ i)
  have he : ENNReal.ofReal (socketMass x.1 i) * f (attachBits x i) = 0 :=
    nonpos_iff_eq_zero.mp (h₁.trans hx.le)
  by_contra hh
  rw [show f (attachBits x i) = 1 from Set.indicator_of_mem hh _,mul_one] at he
  exact (ENNReal.ofReal_pos.mpr ht).ne' he

#print axioms flag_enn
#print axioms flag_ae
end Response.SATModel.ReverseReport.Cavity

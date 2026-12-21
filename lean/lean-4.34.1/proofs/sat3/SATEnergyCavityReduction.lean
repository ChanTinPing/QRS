module

public import SATEnergyCavityPorts
public import Response.SAT.Batch
public import Response.SAT.Cont
@[expose] public section

/-! Pass from (8) to a single scalar score using the complementary
coordinates for Poisson products and the same two-arm price everywhere. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open ER SAT SAT.Reflection Observation

def neg (x : UnitInterval) : UnitInterval :=
  ⟨1-x.val,sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩

@[fun_prop] theorem neg_cont : Continuous neg := by unfold neg; fun_prop

def neg2 : Input → Input := Prod.map neg neg

theorem neg2_cont : Continuous neg2 := neg_cont.prodMap neg_cont

def invBase (ρ : ER.Law) : ER.Law :=
  ⟨ρ.toMeasure.map neg,(Measure.isProbabilityMeasure_map_iff neg_cont.measurable.aemeasurable).mpr inferInstance⟩

def invLaw (μ : ChannelLaw) : ChannelLaw :=
  ⟨μ.toMeasure.map neg2,(Measure.isProbabilityMeasure_map_iff neg2_cont.measurable.aemeasurable).mpr inferInstance⟩

theorem inv_safe {ρ : ER.Law} (hr : Regular ρ) : safe (invBase ρ) := by
  change (∀ᵐ x ∂ρ.toMeasure.map neg,0 < x.val) ∧ Integrable reciprocal (ρ.toMeasure.map neg)
  exact ⟨(ae_map_iff neg_cont.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)).mpr
      (hr.1.mono fun x hx => sub_pos.mpr hx),
    (integrable_map_measure reciprocal_meas.aestronglyMeasurable
      neg_cont.measurable.aemeasurable).mpr hr.2⟩

theorem inv_cal {ρ : ER.Law} {μ : ChannelLaw} (h : Calibrated ρ μ) :
    Calibrated (invBase ρ) (invLaw μ) := by
  intro g hg
  obtain ⟨hf,hu⟩ := h (fun x => g (neg x)) (hg.comp neg_cont)
  have hq : Continuous (fun q : Input => g q.1) := hg.comp continuous_fst
  have hw : Continuous (fun q : Input => q.2.val * g q.1) := by fun_prop
  have hl : Continuous (fun x : UnitInterval => x.val * g x) := by fun_prop
  rw [show (invLaw μ).toMeasure = μ.toMeasure.map neg2 from rfl,
      show (invBase ρ).toMeasure = ρ.toMeasure.map neg from rfl,
      integral_map neg2_cont.measurable.aemeasurable hq.aestronglyMeasurable,
      integral_map neg_cont.measurable.aemeasurable hg.aestronglyMeasurable,
      integral_map neg2_cont.measurable.aemeasurable hw.aestronglyMeasurable,
      integral_map neg_cont.measurable.aemeasurable hl.aestronglyMeasurable]
  refine ⟨hf,?_⟩
  change (∫ x, (1-x.2.val) * g (neg x.1) ∂μ.toMeasure) =
    ∫ x, (1-x.val) * g (neg x) ∂ρ.toMeasure
  simp only [sub_mul,one_mul]
  rw [integral_sub (compact_int (by fun_prop))
      (compact_int (by fun_prop)),
    integral_sub (compact_int (show Continuous (fun x => g (neg x)) from hg.comp neg_cont)) (compact_int (by fun_prop)),
    hf,hu]

theorem inv_pair (μ ν : ChannelLaw) : invLaw (pushPair mult_cont μ ν) = hit μ ν := by
  apply Subtype.ext
  change ((coupled μ ν).map (pairWith mult)).map neg2 =
    (coupled μ ν).map (pairWith avoid)
  exact Measure.map_map neg2_cont.measurable (pair_cont mult_cont).measurable

theorem inv_scalar (ρ : ER.Law) :
    invBase (pushScalar mult_cont ρ ρ) = pushScalar avoid_cont ρ ρ := by
  apply Subtype.ext
  change ((independent ρ ρ).map (Function.uncurry mult)).map neg =
    (independent ρ ρ).map (Function.uncurry avoid)
  exact Measure.map_map neg_cont.measurable mult_cont.measurable

theorem inv_mixed (μ : ChannelLaw) (i j : ℕ) : mixed (invLaw μ) i j = fail μ i j := by
  rw [mixed,show (invLaw μ).toMeasure = μ.toMeasure.map neg2 from rfl,
    integral_map neg2_cont.measurable.aemeasurable (mono_cont i j).aestronglyMeasurable]
  rfl

theorem hit_fee (μ : ChannelLaw) : fee (invLaw μ) (hit μ μ) = edge μ μ μ := by
  have h : coupled (invLaw μ) (hit μ μ) =
      (product μ μ μ).map (Prod.map neg2 (pairWith avoid)) :=
    Measure.map_prod_map μ.toMeasure (coupled μ μ) neg2_cont.measurable
      (pair_cont avoid_cont).measurable
  have hm : Measurable (fun p => logCost (like p)) := like_meas.mul like_meas.log
  rw [fee,h,integral_map (neg2_cont.measurable.prodMap (pair_cont avoid_cont).measurable).aemeasurable
    hm.aestronglyMeasurable,edge]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [like,applyVal,alive,W,before,after,neg2,neg,Prod.map,pairWith,avoid,stay,raw,
    posterior,SAT.prior]
  congr 2 <;> ring

def physical (ν κ : ChannelLaw) :=
  let a := batch Boundary.rate (invLaw κ)
  fee a a + Boundary.density * edge ν ν ν -
    3*Boundary.density * fee (invLaw ν) (invLaw κ)

theorem physical_product (ν : ChannelLaw) :
    physical ν (pushPair mult_cont ν ν) = score Boundary.rate ν := by
  simp only [physical,inv_pair,batch_hit,hit_fee,score]
  change siteEntropy Boundary.rate ν + _ - _ = _
  rw [Boundary.rate]
  ring

#print axioms physical_product
end Response.SATModel.ReverseReport.Cavity
end

noncomputable section
open scoped Classical Topology
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open ER SAT SAT.Reflection Observation

variable {X : Type} [TopologicalSpace X] {A B : X → ChannelLaw} {ρ σ : ER.Law}
def MC (A : X → ChannelLaw) := ∀ i j : ℕ, Continuous (fun x => mixed (A x) i j)

theorem MC.of_cont (h : Continuous A) : MC A :=
  fun i j => (mixed_cont i j).comp h

theorem MC.comp_inv (ha : MC A) : MC (fun x => invLaw (A x)) := by
  intro i j
  simp only [inv_mixed,fail_eq,reversePowers]
  unfold MC at ha
  fun_prop

theorem MC.product (ha : MC A) : MC (fun x => pushPair mult_cont (A x) (A x)) := by
  intro i j
  simp only [mult_mixed]
  exact (ha _ _).mul (ha _ _)

theorem MC.poisson (ha : MC A) : MC (fun x => batch Boundary.rate (A x)) := by
  intro i j
  simp only [batch_moment Boundary.rate_pos.le]
  exact (continuous_const.mul ((ha i j).sub continuous_const)).rexp

theorem MC.pay (ha : MC A) (hb : MC B) (ra : safe ρ) (rb : safe σ)
    (ca : ∀ x, Calibrated ρ (A x)) (cb : ∀ x, Calibrated σ (B x)) :
    Continuous (fun x => fee (A x) (B x)) := by
  have h : Continuous (fun x => ∑' i, partialBill (A x) (B x) i) := by
    refine continuous_tsum (f:=fun i x => partialBill (A x) (B x) i)
      (fun i => ?_) ra.cover_sum.summable ?_
    · simp only [partialBill,fail_eq,reversePowers]
      unfold MC at ha hb
      fun_prop
    · intro i x
      obtain ⟨hl,hu⟩ := partial_bounds (ca x) (B x) i
      exact (Real.norm_of_nonneg hl).le.trans hu
  apply (h.add (continuous_const (y:=baseline ρ σ))).congr
  intro x
  have hs := series_total ((ca x).safe ra) (B x)
  simp only [Pi.add_apply,hs.tsum_eq]
  linarith only [fee_offset (ca x) (cb x) ra rb]

def rest (ν κ : ChannelLaw) :=
  let a := batch Boundary.rate (invLaw κ)
  fee a a - 3*Boundary.density * fee (invLaw ν) (invLaw κ)

abbrev ρ₀ := Boundary.prior
abbrev σ₀ := pushScalar mult_cont ρ₀ ρ₀

theorem MC.rest_cont (ha : MC A) (hb : MC B)
    (ca : ∀ x, Calibrated ρ₀ (A x)) (cb : ∀ x, Calibrated σ₀ (B x)) :
    Continuous (fun x => rest (A x) (B x)) := by
  have hh (x) : calibrated ρ₀ (invLaw (B x)) := by
    have h := inv_cal (cb x)
    unfold σ₀ at h
    rw [inv_scalar] at h
    exact h
  have hx := Boundary.regular.safe_arm Boundary.rate
  exact (hb.comp_inv.poisson.pay hb.comp_inv.poisson hx hx
    (fun x => (hh x).batch_law _) (fun x => (hh x).batch_law _)).sub
    (continuous_const.mul (ha.comp_inv.pay hb.comp_inv (inv_safe Boundary.regular)
      Boundary.regular.avoid_safe (fun x => inv_cal (ca x)) hh))

#print axioms MC.rest_cont
end Response.SATModel.ReverseReport.Cavity
end


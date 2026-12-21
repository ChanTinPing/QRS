module

public import SATReverseOracleLift
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

def shapeBill (d n j : ℕ) := ((j:ℝ)+2)*(n+1:ℝ)*(meanGap d+meanGap d)

theorem shapeBill_limit (n j : ℕ) : Tendsto (fun d=>shapeBill d n j) atTop (𝓝 0) := by
  simpa only [shapeBill,add_zero,mul_zero] using
    (gap_limit.add gap_limit).const_mul (((j:ℝ)+2)*(n+1:ℝ))

theorem right_bill (L : CPost K κ) (n j : ℕ) :
    |bill d n j K.familyC - SAT.mixed κ n j| ≤ shapeBill d n j := by
  let f := fun t=>L.value n t * (Cprior t).val^j
  have hf : Measurable f := (L.meas_value Cprior_meas K.c_meas n).mul
    (Cprior_meas.subtypeVal.pow_const j)
  have hm : MeasurePreserving Prod.fst fields Cground := measurePreserving_fst (μ:=Cground) (ν:=signPair)
  have hi : (∫ t : Arena,f t.1 ∂fields) = SAT.mixed κ n j := by
    rw [←integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,hm.map_eq,
      L.mixed Cprior_meas K.c_meas]
  rw [← hi]
  refine bill_gap n j K.familyC (hf.comp measurable_fst) ?_
  filter_upwards [hm.quasiMeasurePreserving.ae (L.max n)] with t ht
  have hv : scoreTop n (t.1.1 0) (t.1.2 0) (K.familyC (frame d t)) = L.value n t.1 :=
    (peak.join_trial n _ _ (K.c t.1) ht).csSup_eq
  rw [display,hv]
  rfl

theorem left_bill (L : VPost K ν) (n j : ℕ) :
    |bill d n j K.familyV - (SAT.mixed ν n j)^2| ≤ shapeBill d n j := by
  let f := fun t=>L.value n t * (Vprior t).val^j
  have hf : Measurable f := (L.meas_value Vprior_meas K.v_meas n).mul
    (Vprior_meas.subtypeVal.pow_const j)
  let g := fun t : (WholeHalf × Bool) × WholeHalf × Bool=>f t.1*f t.2
  have hg : Measurable g := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hi : (∫ t : Arena,g (bipartiteSplit t) ∂fields) = (SAT.mixed ν n j)^2 := by
    rw [←integral_map paired_fields.measurable.aemeasurable hg.aestronglyMeasurable,paired_fields.map_eq,
      L.mixed Vprior_meas K.v_meas,pow_two,←integral_prod_mul]
  rw [← hi]
  refine bill_gap n j K.familyV (hg.comp paired_fields.measurable) ?_
  filter_upwards [paired_fields.quasiMeasurePreserving.ae (L.max_pair n)] with t ht
  have hv : scoreTop n (t.1.1 0) (t.1.2 0) (K.familyV (frame d t)) =
      L.value n (bipartiteSplit t).1 * L.value n (bipartiteSplit t).2 :=
    (peak.parallel_trial n _ _ (K.v (bipartiteSplit t).1) (K.v (bipartiteSplit t).2) ht).csSup_eq
  rw [display,hv,mul_pow,mul_mul_mul_comm]
  rfl

#print axioms left_bill
#print axioms right_bill
end Response.SATModel.ReverseReport.Cavity

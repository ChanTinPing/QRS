module

public import SATEnergyTrueEdgeReadFiltration
public import SATReverseInvMoments
@[expose] public section

/-! XXVI(4)'s true cancellation at the distinguished clause port.
The density fixes the first incoming variable bit to zero. It does
not reweight any bare half. Conditional on the complete bare triple,
the other two marked halves retain their independent cavity laws. -/
noncomputable section
open scoped Classical ProbabilityTheory ENNReal
open MeasureTheory ProbabilityTheory Filter Set Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def zeroIncoming : Set MarkedTriple := variableBitEvent false ×ˢ Set.univ

theorem zeroIncoming_measurable : MeasurableSet zeroIncoming :=
  (variableBitEvent_measurable _).prod MeasurableSet.univ

theorem zeroIncoming_legal : zeroIncoming⊆allFalseMarksᶜ := by
  intro p hp hb
  have hf : rootWarning p.1=false := hp.1
  have ht : rootWarning p.1=true := hb.1
  simp [hf] at ht

def zeroMass (p : BareTriple) : ℝ≥0∞ := ENNReal.ofReal (1-(p.1 0).val)

def edgeNormalizer (p : BareTriple) : ℝ≥0∞ :=
  ENNReal.ofReal (1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val)

theorem rawClauseKernel_zero_mass :
    ∀ᵐ p ∂clauseBareLaw,rawClauseKernel p zeroIncoming=zeroMass p ∧ 0<zeroMass p := by
  have hH : ∀ᵐ p ∂clauseBareLaw,
      halfFullKernel p.1 (rootWarning ⁻¹' {true})=ENNReal.ofReal (p.1 0).val :=
    Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass
  have hGood : ∀ᵐ p ∂clauseBareLaw,goodBare p.1 :=
    Measure.quasiMeasurePreserving_fst.ae goodBare_ae
  have hcomp : variableBitEvent false=(rootWarning ⁻¹' {true})ᶜ := by
    ext m
    cases hm : rootWarning m <;> simp [variableBitEvent,hm]
  filter_upwards [hH,hGood] with p h hg
  refine ⟨?_,ENNReal.ofReal_pos.mpr (sub_pos.mpr (hg.2 []))⟩
  unfold rawClauseKernel zeroIncoming zeroMass
  rw [Kernel.parallelComp_apply,Measure.prod_prod,measure_univ,mul_one,hcomp,
    measure_compl ((measurableSet_singleton _).preimage rootWarning_measurable)
       (measure_ne_top _ _),measure_univ,h,ENNReal.ofReal_sub _ (p.1 0).property.1,
    ENNReal.ofReal_one]

def edgeCavityWeight (w : LiteralEdgeWorld) : ℝ≥0∞ :=
  zeroIncoming.indicator (fun _ => edgeNormalizer w.1 / zeroMass w.1) w.2

theorem edgeCavityWeight_measurable : Measurable edgeCavityWeight := by
  have he : Measurable (fun w : LiteralEdgeWorld => edgeNormalizer w.1 / zeroMass w.1) := by
    unfold edgeNormalizer zeroMass
    fun_prop
  change Measurable ((Prod.snd ⁻¹' zeroIncoming).indicator
    (fun w : LiteralEdgeWorld => edgeNormalizer w.1 / zeroMass w.1))
  exact he.indicator (zeroIncoming_measurable.preimage measurable_snd)

def edgeCavityKernel : Kernel BareTriple MarkedTriple :=
  keepKernel rawClauseKernel zeroIncoming zeroIncoming_measurable

instance : IsMarkovKernel edgeCavityKernel := by
  unfold edgeCavityKernel
  infer_instance

theorem edgeCavityKernel_cancel :
    ∀ᵐ p ∂clauseBareLaw,∀ s : Set MarkedTriple,MeasurableSet s →
      ∫⁻ q in s,edgeCavityWeight (p,q) ∂clauseLegalMeasure p = edgeCavityKernel p s := by
  filter_upwards [rawClauseKernel_zero_mass,rawClauseKernel_normalizer,clauseLegalMeasure_actual] with
    p hp hn ha
  intro s hs
  have ha' := ha (s∩zeroIncoming) (hs.inter zeroIncoming_measurable)
  rw [Set.inter_assoc,Set.inter_eq_left.mpr zeroIncoming_legal] at ha'
  change clauseLegalMeasure p (s ∩ zeroIncoming) =
    rawClauseKernel p (s ∩ zeroIncoming) / edgeNormalizer p at ha'
  have hI : (clauseLegalMeasure p).restrict s zeroIncoming =
      clauseLegalMeasure p (s∩zeroIncoming) := by
    rw [Measure.restrict_apply zeroIncoming_measurable,Set.inter_comm]
  have hN : edgeNormalizer p≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr hn.2)
  have hZ : zeroMass p≠0 := ne_of_gt hp.2
  unfold edgeCavityKernel
  change (∫⁻ q in s,zeroIncoming.indicator (fun _ : MarkedTriple => edgeNormalizer p / zeroMass p) q
    ∂clauseLegalMeasure p)=_
  rw [lintegral_indicator zeroIncoming_measurable,lintegral_const,Measure.restrict_apply_univ,hI,ha',
    keepKernel_apply_of_ne_zero rawClauseKernel _ zeroIncoming_measurable p
      (by rw [hp.1]; exact hZ) s hs,hp.1]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = rawClauseKernel p (s∩zeroIncoming) *
        (edgeNormalizer p * (edgeNormalizer p)⁻¹) * (zeroMass p)⁻¹ := by ac_rfl
    _ = _ := by
      rw [ENNReal.mul_inv_cancel hN ENNReal.ofReal_ne_top,mul_one]

theorem edgeCavityWeight_exact :
    rootedClauseWarningLaw.withDensity edgeCavityWeight =
      clauseBareLaw ⊗ₘ edgeCavityKernel := by
  ext s hs
  rw [withDensity_apply _ hs,← lintegral_indicator hs,rootedClauseWarningLaw,
    Measure.lintegral_compProd (edgeCavityWeight_measurable.indicator hs),Measure.compProd_apply hs]
  apply lintegral_congr_ae
  filter_upwards [edgeCavityKernel_cancel] with p hp
  have he :
      (fun q => s.indicator edgeCavityWeight (p,q)) =
        ((fun q => (p,q)) ⁻¹' s).indicator (fun q => edgeCavityWeight (p,q)) := by
    rfl
  rw [he,lintegral_indicator (hs.preimage measurable_prodMk_left)]
  exact hp _ (hs.preimage measurable_prodMk_left)

theorem edgeCavityKernel_law :
    ∀ᵐ p ∂clauseBareLaw,edgeCavityKernel p =
      (cond (halfFullKernel p.1) (variableBitEvent false)).prod
        ((halfFullKernel p.2.1).prod (halfFullKernel p.2.2)) := by
  filter_upwards [rawClauseKernel_zero_mass] with p hp
  calc
    _ = cond (rawClauseKernel p) zeroIncoming := by
        ext s hs
        rw [edgeCavityKernel,keepKernel_apply_of_ne_zero rawClauseKernel _ zeroIncoming_measurable p
          (by rw [hp.1]; exact ne_of_gt hp.2) s hs,cond_apply zeroIncoming_measurable,
          div_eq_mul_inv,mul_comm,Set.inter_comm]
    _ = _ := by
      unfold zeroIncoming rawClauseKernel
      rw [Kernel.parallelComp_apply,Kernel.parallelComp_apply, ← cond_product_rect _ _
        (variableBitEvent_measurable _) MeasurableSet.univ,cond_univ]

theorem edgeCavityWeight_bare_preserved :
    Measure.map Prod.fst (rootedClauseWarningLaw.withDensity edgeCavityWeight)=clauseBareLaw := by
  rw [edgeCavityWeight_exact]
  exact Measure.fst_compProd _ _

#print axioms edgeCavityWeight_exact
#print axioms edgeCavityKernel_law
#print axioms edgeCavityWeight_bare_preserved
end Response.SATModel.ReverseReport


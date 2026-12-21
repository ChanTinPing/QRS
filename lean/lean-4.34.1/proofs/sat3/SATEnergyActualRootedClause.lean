module

public import SATEnergyActualHalfKernel
@[expose] public section

/-!
# The actual clause-root experiment on full marked halves

First draw three independent bare halves. Then independently
continue their true conditional BP histories, and condition *inside
that same bare triple* on not receiving three false messages. The
normalizer and the unaltered bare marginal are verified exactly.
-/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

section Keep
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) [IsMarkovKernel K] (keep : Set B) (hm : MeasurableSet keep)

def keepKernel : Kernel A B where
  toFun p := if K p keep = 0 then K p else (K p keep)⁻¹ • (K p).restrict keep
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [show ∀ p, (if K p keep = 0 then K p else (K p keep)⁻¹ • (K p).restrict keep) s =
        if K p keep = 0 then K p s else (K p keep)⁻¹ * K p (s ∩ keep) from fun p => by
          split <;> simp [*,Measure.restrict_apply hs]]
    exact Measurable.ite (measurableSet_eq_fun (K.measurable_coe hm) measurable_const)
      (K.measurable_coe hs) ((K.measurable_coe hm).inv.mul (K.measurable_coe (hs.inter hm)))

instance : IsMarkovKernel (keepKernel K keep hm) :=
  ⟨fun p => ⟨by
    change (if K p keep = 0 then K p else (K p keep)⁻¹ • (K p).restrict keep) Set.univ = 1
    by_cases h : K p keep = 0
    · simp [h]
    · rw [ite_eq_right h,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩⟩

omit [IsMarkovKernel K] in
theorem keepKernel_apply_of_ne_zero (p : A) (h : K p keep ≠ 0) (S : Set B) (hS : MeasurableSet S) :
    keepKernel K keep hm p S = K p (S ∩ keep) / K p keep := by
  change (if K p keep = 0 then K p else (K p keep)⁻¹ • (K p).restrict keep) S = _
  rw [ite_eq_right h,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply hS,div_eq_mul_inv,mul_comm]
end Keep

abbrev BareTriple := WholeHalf × WholeHalf × WholeHalf
abbrev MarkedTriple := MarkedPath × MarkedPath × MarkedPath

def clauseBareLaw : Measure BareTriple := wholeBareLaw.prod (wholeBareLaw.prod wholeBareLaw)

instance : IsProbabilityMeasure clauseBareLaw := by
  unfold clauseBareLaw
  infer_instance

def rawClauseKernel : Kernel BareTriple MarkedTriple := halfFullKernel ∥ₖ (halfFullKernel ∥ₖ halfFullKernel)

instance : IsMarkovKernel rawClauseKernel := by
  unfold rawClauseKernel
  infer_instance

def allFalseMarks : Set MarkedTriple :=
  (rootWarning ⁻¹' {true}) ×ˢ ((rootWarning ⁻¹' {true}) ×ˢ (rootWarning ⁻¹' {true}))

theorem allFalseMarks_measurable : MeasurableSet allFalseMarks :=
  let h := (measurableSet_singleton true).preimage rootWarning_measurable
  h.prod (h.prod h)

def clauseLegalMeasure : Kernel BareTriple MarkedTriple :=
  keepKernel rawClauseKernel allFalseMarksᶜ allFalseMarks_measurable.compl

instance : IsMarkovKernel clauseLegalMeasure := by
  unfold clauseLegalMeasure
  infer_instance

theorem rawClauseKernel_fail_mass :
    ∀ᵐ p ∂clauseBareLaw,rawClauseKernel p allFalseMarks =
      ENNReal.ofReal ((p.1 0).val*(p.2.1 0).val*(p.2.2 0).val) := by
  have hTail : ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw,
      halfFullKernel p.1 (rootWarning ⁻¹' {true}) = ENNReal.ofReal (p.1 0).val ∧
      halfFullKernel p.2 (rootWarning ⁻¹' {true}) = ENNReal.ofReal (p.2 0).val :=
    (Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass).and
      (Measure.quasiMeasurePreserving_snd.ae halfFullKernel_root_mass)
  have hHead : ∀ᵐ p ∂clauseBareLaw,
      halfFullKernel p.1 (rootWarning ⁻¹' {true}) = ENNReal.ofReal (p.1 0).val :=
    Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass
  filter_upwards [hHead,Measure.quasiMeasurePreserving_snd.ae hTail] with p h₁ htail
  rcases htail with ⟨h₂,h₃⟩
  unfold rawClauseKernel allFalseMarks
  rw [Kernel.parallelComp_apply,Kernel.parallelComp_apply,Measure.prod_prod,Measure.prod_prod,
    h₁,h₂,h₃,ENNReal.ofReal_mul (mul_nonneg (p.1 0).property.1 (p.2.1 0).property.1),
    ENNReal.ofReal_mul (p.1 0).property.1,mul_assoc]

theorem rawClauseKernel_normalizer :
    ∀ᵐ p ∂clauseBareLaw,
      rawClauseKernel p allFalseMarksᶜ =
        ENNReal.ofReal (1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val) ∧
      0 < (1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val) := by
  have hHead : ∀ᵐ p ∂clauseBareLaw,goodBare p.1 := Measure.quasiMeasurePreserving_fst.ae goodBare_ae
  filter_upwards [rawClauseKernel_fail_mass,hHead] with p h hgood
  refine ⟨?_,?_⟩
  · rw [measure_compl allFalseMarks_measurable (measure_ne_top _ _),measure_univ,h,
      ENNReal.ofReal_sub 1 (mul_nonneg (mul_nonneg (p.1 0).property.1 (p.2.1 0).property.1)
        (p.2.2 0).property.1),ENNReal.ofReal_one]
  · have hL := mul_le_of_le_one_right (p.1 0).property.1 (p.2.1 0).property.2
    have hR := mul_le_of_le_one_right (mul_nonneg (p.1 0).property.1 (p.2.1 0).property.1) (p.2.2 0).property.2
    have hh : (p.1 0).val < 1 := hgood.2 []
    linarith

theorem clauseLegalMeasure_actual :
    ∀ᵐ p ∂clauseBareLaw,∀ S : Set MarkedTriple,MeasurableSet S →
      clauseLegalMeasure p S = rawClauseKernel p (S ∩ allFalseMarksᶜ) /
        ENNReal.ofReal (1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val) := by
  filter_upwards [rawClauseKernel_normalizer] with p hp
  intro S hS
  have hz : rawClauseKernel p allFalseMarksᶜ ≠ 0 := by
    rw [hp.1]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp.2)
  exact (keepKernel_apply_of_ne_zero rawClauseKernel _ allFalseMarks_measurable.compl
    p hz S hS).trans (by rw [hp.1])

def rootedClauseWarningLaw : Measure (BareTriple × MarkedTriple) := clauseBareLaw ⊗ₘ clauseLegalMeasure

theorem rootedClauseBare_preserved : Measure.map Prod.fst rootedClauseWarningLaw = clauseBareLaw :=
  Measure.fst_compProd clauseBareLaw clauseLegalMeasure

#print axioms keepKernel_apply_of_ne_zero
#print axioms rawClauseKernel_normalizer
#print axioms clauseLegalMeasure_actual
#print axioms rootedClauseBare_preserved
end Response.SATModel.EnergyBridge
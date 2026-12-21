module

public import SATEnergyPriceColumnsBary
public import SATEnergyWordSaves
@[expose] public section

/-! The full unnormalized tax at each public owner is exactly the
intensity of its marked ports. No exceptional treatment of empty words. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
open EnergyBridge Boundary

variable {d : ℕ}
set_option maxHeartbeats 260000

def portPrior (j : SignedLiteralEdgeReport d) := (signedActualEdgeLaw d).real {j}

theorem portProb (d : ℕ) : IsProbabilityMeasure (signedActualEdgeLaw d) :=
  (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2
    inferInstance

theorem wordFinite (d : ℕ) (s : Bool) : IsFiniteMeasure ((nativeLiteralWordSides d).law s) := by
  cases s
  · change IsFiniteMeasure (actualVariableSignedWordLaw d)
    let : IsProbabilityMeasure rootedVariableMarkedLaw := by unfold rootedVariableMarkedLaw; infer_instance
    let : IsProbabilityMeasure (actualVariableSignedWordLaw d) :=
      (Measure.isProbabilityMeasure_map_iff (actualVariableSignedWord_measurable d).aemeasurable).2
        inferInstance
    infer_instance
  · change IsFiniteMeasure (actualClauseSignedWordLaw d)
    let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
      have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
      exact h.trans (show clauseBareLaw Set.univ = 1 from measure_univ)⟩
    let : IsProbabilityMeasure actualClauseSignedWordBase := by
      unfold actualClauseSignedWordBase; infer_instance
    unfold actualClauseSignedWordLaw
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem native_by_type (d : ℕ) (s : Bool) (f : CountedReport (SignedLiteralEdgeReport d) → ℝ≥0∞)
    (hf : Measurable f) :
    (∑' t : PublicType, ∑' w, wordRate d s t w * f ⟨t.1,w⟩) =
      ∫⁻ w, f w ∂(nativeLiteralWordSides d).law s := by
  let _ : MeasurableSingletonClass (CountedReport (SignedLiteralEdgeReport d)) := countedReport_singleton
  conv_rhs => rw [← Measure.sum_smul_dirac ((nativeLiteralWordSides d).law s),lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]
  rw [(_root_.tsum_sigma' (α := ENNReal)),(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro n
  dsimp only
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply tsum_congr
  intro w
  dsimp only [wordRate]
  simp only [ite_mul,zero_mul]
  rw [tsum_eq_single (publicSigns s ⟨n,w⟩)]
  · simp
  · exact fun b hb => ite_eq_right (Ne.symm hb)

theorem native_type_lt (d : ℕ) (s : Bool) (t : PublicType) : typeRate d s t ≠ ∞ := by
  let _ := wordFinite d s
  have hall := native_by_type d s (fun _ => 1) measurable_const
  simp only [mul_one,lintegral_const,one_mul] at hall
  exact ne_top_of_le_ne_top (hall.trans_ne (measure_ne_top _ _)) (_root_.le_tsum (α := ENNReal) _ t)

theorem native_word_lt (d : ℕ) (s : Bool) (t : PublicType) (w) : wordRate d s t w ≠ ∞ :=
  ne_top_of_le_ne_top (native_type_lt d s t) (_root_.le_tsum (α := ENNReal) _ w)

theorem native_word_live (s : Bool) (t : PublicType)
    (w : Fin t.1 → SignedLiteralEdgeReport d) (hw : wordRate d s t w ≠ 0)
    (i : Fin t.1) : signedActualEdgeLaw d {w i} ≠ 0 := by
  intro h
  have ht := wordMass_le_actualSocket ((nativeLiteralWordSides d).law s) ⟨t.1,w⟩ i
  rw [(nativeLiteralWordSides d).same s] at ht
  change _ ≤ realSignedSocketIntensity d {w i} at ht
  rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,h,mul_zero] at ht
  apply hw
  simp [wordRate,le_antisymm ht bot_le]

def atomTax (j : SignedLiteralEdgeReport d) := ENNReal.ofReal (-Real.log (portPrior j))

theorem native_tax_sum (d : ℕ) (s : Bool) :
    (∑' t : PublicType, ∑' w, wordRate d s t w * ∑ i, atomTax (w i)) =
      3 * ENNReal.ofReal density * countableEntropy (signedActualEdgeLaw d) := by
  have hm : Measurable (atomTax (d:=d)) := measurable_of_countable _
  rw [show (fun (t : PublicType) => ∑' w, wordRate d s t w * ∑ i, atomTax (w i)) =
    (fun (t : PublicType) => ∑' w,wordRate d s t w * wordErrors atomTax ⟨t.1,w⟩) by rfl,
    native_by_type d s _ (wordErrors_measurable hm),← fullWordSocketLaw_read _ hm]
  change (∫⁻ j,atomTax j ∂wordSocketLaw ((nativeLiteralWordSides d).law s)) = _
  rw [(nativeLiteralWordSides d).same s]
  change (∫⁻ j,atomTax j ∂realSignedSocketIntensity d) = _
  rw [realSignedSocketIntensity,lintegral_smul_measure,smul_eq_mul,countableEntropy_eq_lintegral]
  rfl

#print axioms native_tax_sum
#print axioms native_word_live
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical ENNReal Topology
open Filter MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
open EnergyBridge Boundary
variable {d : ℕ}
set_option maxHeartbeats 260000

theorem prior_bounds (j : SignedLiteralEdgeReport d) : 0 ≤ portPrior j ∧ portPrior j ≤ 1 := by
  let _ := portProb d
  refine ⟨measureReal_nonneg, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

theorem positive_prior (s : Bool) (t : PublicType) (w : Fin t.1 → SignedLiteralEdgeReport d)
    (hw : wordRate d s t w ≠ 0) (i : Fin t.1) : 0 < portPrior (w i) := by
  let _ := portProb d
  exact ENNReal.toReal_pos (native_word_live s t w hw i) (measure_ne_top _ _)

def nativeTax (d : ℕ) (s : Bool) (t : PublicType) :=
  ∑' w, (wordRate d s t w).toReal * taxOf portPrior w

theorem atomTax_sum (w : CountedReport (SignedLiteralEdgeReport d)) :
    (∑ i,atomTax (w.2 i)).toReal = taxOf portPrior w.2 := by
  unfold atomTax
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal
    (neg_nonneg.mpr (Real.log_nonpos (prior_bounds _).1 (prior_bounds _).2))

theorem pay_finite (d : ℕ) (s : Bool) :
    (∑' t : PublicType, ∑' w, wordRate d s t w * ∑ i,atomTax (w i)) ≠ ∞ := by
  rw [native_tax_sum]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    (signedActualEdgeEntropy_finite d)

theorem type_tax (d : ℕ) (s : Bool) (t : PublicType) :
    HasSum (fun w => (wordRate d s t w).toReal * taxOf portPrior w)
      (∑' w, wordRate d s t w * ∑ i,atomTax (w i)).toReal := by
  have h := ne_top_of_le_ne_top (pay_finite d s) (_root_.le_tsum (α := ENNReal) _ t)
  have hs := (ENNReal.summable_toReal h).hasSum
  rw [ENNReal.tsum_toReal_eq (fun w => ne_top_of_le_ne_top h (_root_.le_tsum (α := ENNReal) _ w))]
  simpa only [ENNReal.toReal_mul,fun w => atomTax_sum (d:=d) ⟨t.1,w⟩] using hs

theorem nativeTax_sum (d : ℕ) (s : Bool) :
    HasSum (nativeTax d s) (3 * density * (countableEntropy (signedActualEdgeLaw d)).toReal) := by
  have h := pay_finite d s
  have hs := (ENNReal.summable_toReal h).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun t => ne_top_of_le_ne_top h (_root_.le_tsum (α := ENNReal) _ t)),
      native_tax_sum,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal density_pos.le] at hs
  norm_num at hs
  have he : nativeTax d s = _ := funext fun t => (type_tax d s t).tsum_eq
  rw [he]
  exact hs

#print axioms nativeTax_sum
end Response.SATModel.ReverseReport
end


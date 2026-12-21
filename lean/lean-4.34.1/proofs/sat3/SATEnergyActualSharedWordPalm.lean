module

public import SATEnergyActualNegativeWordPalm
public import SATEnergyActualVariableWordLaw
@[expose] public section

/-! The two physical word laws have the same socket measure on the full
native signed (countable, fixed-depth) report. Multiplicity is literal:
there is one contribution per original position on either side. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

theorem fairBitLaw_as_measure :
    probeMeasure fairBitLaw =
      ENNReal.ofReal (1/2) • (Measure.dirac false+Measure.dirac true) := by
  rw [probeMeasure,Fintype.sum_bool,smul_add]
  have ht : fairBitLaw.w true = (1/2:ℝ) := rfl
  have hf : fairBitLaw.w false = (1/2:ℝ) := by unfold fairBitLaw booleanProbe; norm_num
  rw [ht,hf,add_comm]

theorem signedEdge_lintegral (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z,f z ∂signedActualEdgeLaw d) =
      ENNReal.ofReal (1/2) *
      ((∫⁻ w,f (signedActualEdgeReport d (w,false)) ∂rootedClauseWarningLaw)+
        (∫⁻ w,f (signedActualEdgeReport d (w,true)) ∂rootedClauseWarningLaw)) := by
  let G := f ∘ signedActualEdgeReport d
  have hmG : Measurable G := hf.comp (signedActualEdgeReport_measurable d)
  unfold signedActualEdgeLaw
  rw [lintegral_map hf (signedActualEdgeReport_measurable d),fairBitLaw_as_measure,
    Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul]
  apply congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (1/2) * x)
  let _ : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  change (∫⁻ a,G a ∂rootedClauseWarningLaw.prod (Measure.dirac false+Measure.dirac true)) =
    (∫⁻ w,G (w,false) ∂rootedClauseWarningLaw)+(∫⁻ w,G (w,true) ∂rootedClauseWarningLaw)
  have hI : Measurable (fun b : Bool=>∫⁻ w,G (w,b) ∂rootedClauseWarningLaw) :=
    hmG.lintegral_prod_left'
  rw [lintegral_prod_symm' G hmG,lintegral_add_measure,lintegral_dirac' _ hI,lintegral_dirac' _ hI]

theorem negativePortSum_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) : Measurable (negativePortSum d f) := by
  let F : WholeStar×ℕ→ℝ≥0∞ := fun p=>∑ j : Fin p.2,actualPortProbe d f false j.val p.1
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun p : WholeStar=>∑ i : Fin n,actualPortProbe d f false i.val p)
    exact Finset.measurable_sum Finset.univ (fun (i : Fin n) _ => actualPortProbe_measurable d hf false i.val)
  exact hF.comp (measurable_id.prodMk (countedDegreeNat_measurable.comp measurable_snd))

theorem actualVariableSocket_lintegral (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z,f z ∂wordSocketLaw (actualVariableSignedWordLaw d)) =
      (3*ENNReal.ofReal Boundary.density)*(∫⁻ z,f z ∂signedActualEdgeLaw d) := by
  rw [actualVariableSigned_socket_read d hf]
  let E := fun w : RootVariableWorld => wordErrors f (actualVariableSignedWord d w)
  have hE : Measurable E := (wordErrors_measurable hf).comp (actualVariableSignedWord_measurable d)
  simp_rw [← actualVariableMarkSum]
  unfold rootedVariableMarkedLaw
  rw [Measure.lintegral_compProd hE]
  have hs (p : WholeStar) :
      (∫⁻ r,E (p,r) ∂rootedVariableMarkedKernel p) =
        negativePortSum d f p+positivePortSum d f p := by
    change (∫⁻ r,wordErrors f (actualVariableSignedWord d (p,r)) ∂rootedVariableMarkedKernel p) = _
    simp_rw [actualVariableMarkSum]
    rw [rootedVariableMarkedKernel,Kernel.comap_apply]
    let F (s : Bool) (j : ℕ) := fun r : MarkedPath => f (variablePortSymbol d s j (p,r))
    have h (s : Bool) (j : ℕ) : Measurable (F s j) :=
      (hf.comp (variablePortSymbol_measurable d s j)).comp measurable_prodMk_left
    change (∫⁻ r,(∑ j : Fin p.2.1,F false j.val r)+(∑ j : Fin p.1.1,F true j.val r)
      ∂halfFullKernel (gatherStar p))=_
    rw [lintegral_add_left (Finset.measurable_sum _ (fun j _=>h false j.val)),
      lintegral_finsetSum _ (fun j _=>h false j.val),lintegral_finsetSum _ (fun j _=>h true j.val)]
    rfl
  simp_rw [hs]
  rw [lintegral_add_left (negativePortSum_measurable d hf),actualNegativeWordPalm d hf,
    actualPositiveWordPalm d hf,signedEdge_lintegral d hf,← mul_add,← mul_assoc]
  congr 1
  have hd : 0≤Boundary.density := by
    have h := Boundary.rate_pos.le
    change 0 ≤ 3*Boundary.density/2 at h
    linarith
  change ENNReal.ofReal (3*Boundary.density/2) = _
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hd)]
  congr 1
  ring

theorem actualVariableSigned_socket (d : ℕ) :
    wordSocketLaw (actualVariableSignedWordLaw d) =
      (3*ENNReal.ofReal Boundary.density) • signedActualEdgeLaw d := by
  ext A hA
  let f : SignedLiteralEdgeReport d→ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  change (wordSocketLaw (actualVariableSignedWordLaw d)) A = _
  rw [← lintegral_indicator_one hA]
  change (∫⁻ z,f z ∂wordSocketLaw (actualVariableSignedWordLaw d))=_
  rw [actualVariableSocket_lintegral d hf,show (∫⁻ z,f z ∂signedActualEdgeLaw d)=_ from lintegral_indicator_one hA,
    _root_.smul_apply,smul_eq_mul]

theorem actualSignedWords_shared_socket (d : ℕ) :
    wordSocketLaw (actualVariableSignedWordLaw d) = wordSocketLaw (actualClauseSignedWordLaw d) :=
  (actualVariableSigned_socket d).trans (actualClauseSigned_socket d).symm

#print axioms actualVariableSigned_socket
#print axioms actualSignedWords_shared_socket
end Response.SATModel.EnergyBridge

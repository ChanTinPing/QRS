module

public import SATEnergyRestoredVariableWholeWordLaw
@[expose] public section

/-! True positive word Palm formula for an arbitrary test of the whole
marked word, not just the marked colour. Conditional on the length of
the recovered cavity arm, averaging the original entry costs exactly
1/(length+1). -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def nativePositiveWordProbe (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (i : ℕ) (p : WholeStar) : ℝ≥0∞ :=
  ∫⁻ r,f (actualVariableNamedRead d ((p,r),p.2.1+i)) ∂halfFullKernel (gatherStar p)

theorem nativePositiveWordProbe_measurable (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (i : ℕ) : Measurable (nativePositiveWordProbe d f i) := by
  let G : RootVariableWorld→ℝ≥0∞ := fun w=>f (actualVariableNamedRead d (w,w.1.2.1+i))
  have hLen : Measurable (fun w : RootVariableWorld=>w.1.2.1+i) :=
    ((countedDegreeNat_measurable.comp measurable_snd).comp measurable_fst).add measurable_const
  have hG : Measurable G := (measurable_of_countable f).comp
    ((actualVariableNamedRead_measurable d).comp (measurable_id.prodMk hLen))
  have h := hG.lintegral_kernel_prod_right' (κ:=rootedVariableMarkedKernel)
  unfold nativePositiveWordProbe
  have hh : Measurable (fun p : WholeStar =>∫⁻ r,f (actualVariableNamedRead d ((p,r),p.2.1+i))
      ∂halfFullKernel (gatherStar p)) := by
    simpa only [rootedVariableMarkedKernel,Kernel.comap_apply,G] using h
  exact hh

def nativePositiveWordTotal (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (p : WholeStar) : ℝ≥0∞ :=
  ∑ i : Fin p.1.1,nativePositiveWordProbe d f i.val p

theorem nativePositiveWordTotal_measurable (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    Measurable (nativePositiveWordTotal d f) := by
  let F : WholeStar×ℕ→ℝ≥0∞ := fun w=>∑ i : Fin w.2,nativePositiveWordProbe d f i.val w.1
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun p : WholeStar=>∑ i : Fin n,nativePositiveWordProbe d f i.val p)
    exact Finset.measurable_sum univ (fun (i : Fin n) _=>nativePositiveWordProbe_measurable d f i.val)
  exact hF.comp (measurable_id.prodMk (countedDegreeNat_measurable.comp measurable_fst))

def restoredBareOfLayer (n : ℕ) (y : (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf) :
    BareTriple :=
  appendedOppositeEdgeBare (starFromLayer n (y.1.2,y.2),y.1.1)

theorem restoredBareOfLayer_measurable (n : ℕ) : Measurable (restoredBareOfLayer n) :=
  appendedOppositeEdgeBare_preserving.measurable.comp
    ((((starFromLayer_measurable n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk
      (measurable_fst.comp measurable_fst))

def restoredPositiveWordProbe (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (n : ℕ) (i : Fin (n+1)) (z : (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf) :
    ℝ≥0∞ :=
  ∫⁻ r,f (actualVariableNamedRead d (restoredLayerVarWorld n i (z,r),z.2.1+i.val))
    ∂clauseLegalMeasure (restoredBareOfLayer n z)

theorem restoredPositiveWordProbe_measurable (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (n : ℕ) (i : Fin (n+1)) : Measurable (restoredPositiveWordProbe d f n i) := by
  let Z := (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf
  let G := fun w : Z×MarkedTriple=>f (actualVariableNamedRead d
    (restoredLayerVarWorld n i w,w.1.2.1+i.val))
  have hJ : Measurable (fun w : Z×MarkedTriple=>w.1.2.1+i.val) :=
    ((countedDegreeNat_measurable.comp measurable_snd).comp measurable_fst).add measurable_const
  have hG : Measurable G := (measurable_of_countable f).comp
    ((actualVariableNamedRead_measurable d).comp ((restoredLayerVarWorld_measurable n i).prodMk hJ))
  let K := clauseLegalMeasure.comap (restoredBareOfLayer n) (restoredBareOfLayer_measurable n)
  have h := hG.lintegral_kernel_prod_right' (κ:=K)
  unfold restoredPositiveWordProbe
  exact (show Measurable (fun w : Z=>∫⁻ r,f (actualVariableNamedRead d
    (restoredLayerVarWorld n i (w,r),w.2.1+i.val)) ∂clauseLegalMeasure (restoredBareOfLayer n w)) by
    simpa only [K,Kernel.comap_apply,G] using h)

theorem nativePositiveWordProbe_restore (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (n : ℕ) (i : Fin (n+1)) :
    ∀ᵐ w ∂positiveArmLayerLaw (n+1),
      nativePositiveWordProbe d f i.val (starFromLayer (n+1) w) =
        restoredPositiveWordProbe d f n i (orderedEdgeEnvironment n i w) := by
  filter_upwards [restoredLayerVarWorld_law n i] with w hw
  let G := fun a : RootVariableWorld=>f (actualVariableNamedRead d (a,w.2.1+i.val))
  have hG : Measurable G := (measurable_of_countable f).comp
    ((actualVariableNamedRead_measurable d).comp (measurable_id.prodMk measurable_const))
  let z := orderedEdgeEnvironment n i w
  have hM : Measurable (fun r=>restoredLayerVarWorld n i (z,r)) :=
    (restoredLayerVarWorld_measurable n i).comp measurable_prodMk_left
  change (∫⁻ r,G (starFromLayer (n+1) w,r)
      ∂halfFullKernel (gatherStar (starFromLayer (n+1) w))) =
      ∫⁻ r,G (restoredLayerVarWorld n i (z,r)) ∂clauseLegalMeasure (restoredBareOfLayer n z)
  rw [← lintegral_map hG measurable_prodMk_left,← lintegral_map hG hM]
  exact congrArg (fun ν : Measure RootVariableWorld=>∫⁻ p,G p ∂ν) hw.symm

theorem actualPositiveWordPalm_full (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ p,nativePositiveWordTotal d f p ∂wholeStarLaw) =
      ENNReal.ofReal Boundary.rate * (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Boundary.rate n) *
        (((n+1:ℕ):ℝ≥0∞)⁻¹ *
          (∫⁻ z,∑ i : Fin (n+1),restoredPositiveWordProbe d f n i z
            ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure))) := by
  rw [actualStar_integral_positive_layers (nativePositiveWordTotal_measurable d f),
    max_eq_left Boundary.rate_pos.le,tsum_eq_zero_add' (CompleteLattice.summable (α := ℝ≥0∞))]
  have hz : (∫⁻ u : OldArmLayer 0,nativePositiveWordTotal d f (starFromLayer 0 u) ∂positiveArmLayerLaw 0)=0 := by
    simp [nativePositiveWordTotal,starFromLayer]
  rw [show (∫⁻ u : OldArmLayer 0,nativePositiveWordTotal d f (⟨0,u.1⟩,u.2)
      ∂(piReport wholeChildPrior.toMeasure 0).prod wholeStarArm.toMeasure)=0 from hz,mul_zero,zero_add]
  have hh (n : ℕ) :
      (∫⁻ w : OldArmLayer (n+1),nativePositiveWordTotal d f (starFromLayer (n+1) w)
        ∂positiveArmLayerLaw (n+1)) =
      ∫⁻ w,∑ i : Fin (n+1),restoredPositiveWordProbe d f n i (orderedEdgeEnvironment n i w)
        ∂positiveArmLayerLaw (n+1) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.2 (nativePositiveWordProbe_restore d f n)] with w hw
    exact Finset.sum_congr rfl (fun i _=>hw i)
  change (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Boundary.rate (n+1)) *
      ∫⁻ w : OldArmLayer (n+1),nativePositiveWordTotal d f (starFromLayer (n+1) w)
        ∂positiveArmLayerLaw (n+1))=_
  simp_rw [hh]
  exact ordered_namedPoisson_sum wholeChildPrior wholeStarArm.toMeasure Boundary.rate
    Boundary.rate_pos.le (restoredPositiveWordProbe d f) (restoredPositiveWordProbe_measurable d f)

#print axioms nativePositiveWordProbe_restore
#print axioms actualPositiveWordPalm_full
end Response.SATModel.EnergyBridge

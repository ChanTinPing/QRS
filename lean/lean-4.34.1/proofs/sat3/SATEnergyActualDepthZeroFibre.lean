module

public import SATEnergyActualNativeLocalBits
@[expose] public section

/-! At the fixed actual variable star, conditioning on the finite depth-zero
native whole word is exactly d401's ordered physical clause-conjunction
fibre. In particular it does not expose both child warning marks of a clause. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Set
namespace Response.SATModel.EnergyBridge

theorem actualNativeDecodedBits_legal :
    ∀ᵐ p ∂wholeStarLaw,∀ᵐ r ∂halfFullKernel (gatherStar p),
      groupedLegal (gatherStar p) (decodeActualClauseReports (gatherStar p) r) := by
  have hPres : MeasurePreserving gatherStar wholeStarLaw wholeBareLaw :=
    ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
  filter_upwards [actualHalf_selectedPhysicalChildren,
    hPres.quasiMeasurePreserving.ae decodeActualChildren_assembled_ae] with p hL hD
  let q := gatherStar p
  rw [hL]
  apply (ae_map_iff (assembledHalf_measurable q).aemeasurable
    ((groupedLegal_measurable q).preimage (decodeActualClauseReports_measurable q))).2
  have hKeep : ∀ᵐ r ∂selectedPhysicalChildren p,r∈keptChildHistories q :=
    ae_cond_mem (keptChildHistories_measurable q)
  have hInv : ∀ᵐ r ∂selectedPhysicalChildren p,decodeActualChildren q (assembledHalf q r)=r :=
    (cond_absolutelyContinuous (μ:=rawChildHistories q) (s:=keptChildHistories q)).ae_le hD
  filter_upwards [hKeep,hInv] with r hr hi
  unfold decodeActualClauseReports
  rw [hi]
  rw [← groupPhysicalChild_legal_preimage] at hr
  exact hr

theorem variableActualDepthZeroWord_conditioned_children :
    ∀ᵐ p ∂wholeStarLaw,∀ᵐ r ∂halfFullKernel (gatherStar p),
      let q := gatherStar p
      let b := groupedWarningBits q (decodeActualClauseReports q r)
      Measure.map (decodeActualClauseReports q)
        (ProbabilityTheory.cond (halfFullKernel q)
          ((fun u=>actualVariableSignedWord 0 (p,u)) ⁻¹' {actualVariableSignedWord 0 (p,r)})) =
      Measure.pi (fun c=>ProbabilityTheory.cond (rawOneClauseHistory q c) (clauseBitEvent (b c))) := by
  have hPres : MeasurePreserving gatherStar wholeStarLaw wholeBareLaw :=
    ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
  filter_upwards [actualNativeLocalHits_are_decodedClauseBits,actualNativeDecodedBits_legal,
    hPres.quasiMeasurePreserving.ae actualHalf_clause_reports_after_true_bits] with p hH hK hF
  filter_upwards [hH,hK] with r hr hk
  intro q b
  let W := (fun u=>actualVariableSignedWord 0 (p,u)) ⁻¹' {actualVariableSignedWord 0 (p,r)}
  let T := (groupedWarningBits q ∘ decodeActualClauseReports q) ⁻¹' {b}
  have he : W=ᵐ[halfFullKernel q] T := by
    filter_upwards [hH] with u hu
    change actualVariableSignedWord 0 (p,u)=actualVariableSignedWord 0 (p,r) ↔
      groupedWarningBits q (decodeActualClauseReports q u)=b
    rw [actualVariableDepthZero_eq_iff_localHit p u r]
    constructor
    · intro h
      funext c
      exact (hu c).trans ((h c.1 c.2.val).trans (hr c).symm)
    · intro h s j
      by_cases hj : j<(originalSignArm p s).1
      · have hj' : j<(actualArm q s).1 := by cases s <;> exact hj
        let c : PhysicalClauseIndex q := ⟨s,⟨j,hj'⟩⟩
        exact (hu c).symm.trans ((congrFun h c).trans (hr c))
      · simp only [nativeLocalHit,ite_eq_right hj]
  change Measure.map (decodeActualClauseReports q) (ProbabilityTheory.cond (halfFullKernel q) W)=_
  have hR := Measure.restrict_congr_set he
  have hMass : halfFullKernel q W=halfFullKernel q T := by
    have hg := congrArg (fun μ : Measure MarkedPath=>μ Set.univ) hR
    simpa only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] using hg
  have hCond : ProbabilityTheory.cond (halfFullKernel q) W=
      ProbabilityTheory.cond (halfFullKernel q) T := by
    unfold ProbabilityTheory.cond
    rw [hMass,hR]
  rw [hCond]
  exact hF b hk

#print axioms actualVariableDepthZero_eq_iff_localHit
#print axioms variableActualDepthZeroWord_conditioned_children
end Response.SATModel.EnergyBridge

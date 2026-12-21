module

public import SATReverseActualCavityWeight
public import SATReverseSocketLaw
@[expose] public section

/-! Exact (1) on the genuine selected edge: the two bare scalar
fields and the two true compatibility bits use the same local
normalizer, before any report or Gibbs-channel weighting. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def edgeX (p : BareTriple) : ℝ := (p.1 0).val
def edgeY (p : BareTriple) : ℝ := (p.2.1 0).val*(p.2.2 0).val

theorem edgeX_mem (p : BareTriple) : edgeX p∈Icc 0 1 := (p.1 0).property

theorem edgeY_mem (p : BareTriple) : edgeY p∈Icc 0 1 :=
  ⟨mul_nonneg (p.2.1 0).property.1 (p.2.2 0).property.1,
    (mul_le_of_le_one_right (p.2.1 0).property.1 (p.2.2 0).property.2).trans (p.2.1 0).property.2⟩

theorem bitMass_mem {x : ℝ} (h : x∈Icc 0 1) (b : Bool) : bitMass x b∈Icc 0 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  · exact h

theorem rawHalf_given_bit (p : WholeHalf)
    (h : halfFullKernel p (rootWarning ⁻¹' {true})=ENNReal.ofReal (p 0).val) (i : Bool) :
    halfFullKernel p (variableBitEvent i)=ENNReal.ofReal (bitMass (p 0).val i) := by
  cases i
  · have he : variableBitEvent false=(rootWarning ⁻¹' {true})ᶜ := by
      ext z
      cases hz : rootWarning z <;> simp [variableBitEvent,hz]
    rw [he,measure_compl ((measurableSet_singleton _).preimage rootWarning_measurable) (measure_ne_top _ _),
      measure_univ,h]
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (p 0).property.1]
    rfl
  · exact h

theorem actualEdgeBitPair_mass (i j : Bool) (hij : ¬(i=true ∧ j=true)) :
    ∀ᵐ p ∂clauseBareLaw,
      clauseLegalMeasure p (variableBitEvent i ×ˢ clauseBitEvent j) =
      ENNReal.ofReal (socketBitLaw (edgeX p) (edgeY p) i j) := by
  have hHead : ∀ᵐ p ∂clauseBareLaw,
      halfFullKernel p.1 (rootWarning ⁻¹' {true})=ENNReal.ofReal (edgeX p) :=
    Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass
  have hTail : ∀ᵐ p : WholeHalf×WholeHalf ∂wholeBareLaw.prod wholeBareLaw,
      halfFullKernel p.1 (rootWarning ⁻¹' {true})=ENNReal.ofReal (p.1 0).val ∧
      halfFullKernel p.2 (rootWarning ⁻¹' {true})=ENNReal.ofReal (p.2 0).val :=
    (Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass).and
      (Measure.quasiMeasurePreserving_snd.ae halfFullKernel_root_mass)
  have hA : (i && j)=false := by cases i <;> cases j <;> simp_all
  filter_upwards [hHead,Measure.quasiMeasurePreserving_snd.ae hTail,clauseLegalMeasure_actual,
    rawClauseKernel_normalizer] with p h₁ h₂ hK hZ
  have hPair : ((halfFullKernel p.2.1).prod (halfFullKernel p.2.2)) (clauseBitEvent true) =
      ENNReal.ofReal (edgeY p) := by
    have hEq : clauseBitEvent true=variableBitEvent true ×ˢ variableBitEvent true := by
      ext r
      exact Bool.and_eq_true_iff
    rw [hEq,Measure.prod_prod,rawHalf_given_bit p.2.1 h₂.1 true,rawHalf_given_bit p.2.2 h₂.2 true]
    change ENNReal.ofReal (p.2.1 0).val*ENNReal.ofReal (p.2.2 0).val=_
    rw [← ENNReal.ofReal_mul (p.2.1 0).property.1]
    rfl
  have hPair' : ((halfFullKernel p.2.1).prod (halfFullKernel p.2.2)) (clauseBitEvent j) =
      ENNReal.ofReal (bitMass (edgeY p) j) := by
    cases j
    · have he : clauseBitEvent false=(clauseBitEvent true)ᶜ := by
        ext z
        simp [clauseBitEvent]
      rw [he,measure_compl (clauseBitEvent_measurable _) (measure_ne_top _ _),measure_univ,hPair]
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (edgeY_mem p).1]
      rfl
    · exact hPair
  have hz : 0<1-edgeX p*edgeY p := by
    simpa only [edgeX,edgeY,mul_assoc] using hZ.2
  rw [hK _ ((variableBitEvent_measurable _).prod (clauseBitEvent_measurable _)),
    Set.inter_eq_left.mpr (edgeBitPair_subset_legal i j hij)]
  unfold rawClauseKernel
  rw [Kernel.parallelComp_apply,Kernel.parallelComp_apply,Measure.prod_prod,
    rawHalf_given_bit p.1 h₁ i,hPair']
  change ENNReal.ofReal (bitMass (edgeX p) i)*ENNReal.ofReal (bitMass (edgeY p) j) /
    ENNReal.ofReal (1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val) = _
  rw [← ENNReal.ofReal_mul (bitMass_mem (edgeX_mem p) i).1,socketBitLaw_active hA]
  rw [show 1-(p.1 0).val*(p.2.1 0).val*(p.2.2 0).val=1-edgeX p*edgeY p by
    unfold edgeX edgeY; ring,← ENNReal.ofReal_div_of_pos hz]
  rfl

def actualEdgeBitBare (i j : Bool) : Measure BareTriple :=
  Measure.map Prod.fst (rootedClauseWarningLaw.restrict
    (Prod.snd ⁻¹' (variableBitEvent i ×ˢ clauseBitEvent j)))

theorem actualEdgeBitBare_density (i j : Bool) (hij : ¬(i=true ∧ j=true)) :
    actualEdgeBitBare i j=clauseBareLaw.withDensity
      (fun p => ENNReal.ofReal (socketBitLaw (edgeX p) (edgeY p) i j)) := by
  ext s hs
  unfold actualEdgeBitBare
  rw [Measure.map_apply measurable_fst hs,Measure.restrict_apply (hs.preimage measurable_fst),
    rootedClauseWarningLaw]
  let t := variableBitEvent i ×ˢ clauseBitEvent j
  have ht : MeasurableSet t := (variableBitEvent_measurable _).prod (clauseBitEvent_measurable _)
  have hE : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
  rw [hE,Measure.compProd_apply_prod hs ht,withDensity_apply _ hs]
  exact lintegral_congr_ae (ae_restrict_of_ae (actualEdgeBitPair_mass i j hij))

#print axioms actualEdgeBitPair_mass
#print axioms actualEdgeBitBare_density
end Response.SATModel.ReverseReport


module

public import SATReverseActualEdgeBits
public import SATReverseCommonWeight
public import SATReverseStationaryAtom
@[expose] public section

/-! The genuine common starting mass for two legal reverse-bit
values. There is no lower bound on an individual conditional
report fibre; the comparison is a domination of measures. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem halfField_measurable : Measurable (fun p : WholeHalf=>(p 0).val) := by
  have hm : Measurable (fun p : WholeHalf=>p 0) := measurable_pi_apply 0
  exact measurable_subtypeVal.comp hm

theorem edgeX_measurable : Measurable edgeX :=
  halfField_measurable.comp measurable_fst

theorem edgeY_measurable : Measurable edgeY :=
  (halfField_measurable.comp (measurable_fst.comp measurable_snd)).mul
    (halfField_measurable.comp (measurable_snd.comp measurable_snd))

theorem edgeFields_interior : ∀ᵐ p ∂clauseBareLaw, edgeX p∈Ico 0 1 ∧ edgeY p∈Ico 0 1 := by
  have hp : ∀ᵐ p ∂wholeBareLaw,(p 0).val<1 := by
    have hm : Measure.map (fun p : WholeHalf=>p 0) wholeBareLaw=Boundary.prior.toMeasure :=
      wholeBareLaw_readField 0
    have h := Boundary.regular.1
    rw [← hm] at h
    have hM : Measurable (fun p : WholeHalf => p 0) := measurable_pi_apply 0
    exact (ae_map_iff hM.aemeasurable
      (measurableSet_lt measurable_subtypeVal measurable_const)).mp h
  change ∀ᵐ p ∂wholeBareLaw.prod (wholeBareLaw.prod wholeBareLaw),_
  have hq : ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw,(p.1 0).val<1 :=
    Measure.quasiMeasurePreserving_fst.ae hp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hq] with p hx hy
  exact ⟨⟨(edgeX_mem p).1,hx⟩,⟨(edgeY_mem p).1,
    (mul_le_of_le_one_right (p.2.1 0).property.1 (p.2.2 0).property.2).trans_lt hy⟩⟩

def actualCommonBare : Measure BareTriple :=
  clauseBareLaw.withDensity (fun p => ENNReal.ofReal (commonZeroWeight (edgeX p) (edgeY p)))

theorem socketBitLaw_zero_false (x y : ℝ) : socketBitLaw x y false false = live00 x y := by
  simp [socketBitLaw,bitMass,compat,live00,div_eq_mul_inv]

theorem socketBitLaw_zero_true (x y : ℝ) : socketBitLaw x y false true = live01 x y := by
  simp [socketBitLaw,bitMass,compat,live01,div_eq_mul_inv]

theorem actualCommonBare_le (j : Bool) : actualCommonBare≤actualEdgeBitBare false j := by
  have h0 : ¬(false=true ∧ j=true) := by simp
  rw [actualEdgeBitBare_density false j h0]
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [actualCommonBare,withDensity_apply _ hs,withDensity_apply _ hs]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae edgeFields_interior] with p hp
  apply ENNReal.ofReal_le_ofReal
  cases j
  · rw [socketBitLaw_zero_false]
    exact (commonZero_live (x:=edgeX p) (y:=edgeY p) hp.1 hp.2).2.1
  · rw [socketBitLaw_zero_true]
    exact (commonZero_live (x:=edgeX p) (y:=edgeY p) hp.1 hp.2).2.2

theorem actualCommonBare_map_le {R : Type*} [MeasurableSpace R] {f : BareTriple→R} (hf : Measurable f)
    (j : Bool) : actualCommonBare.map f≤(actualEdgeBitBare false j).map f := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hf hs,Measure.map_apply hf hs]
  exact actualCommonBare_le j _

theorem halfField_positive_mass : wholeBareLaw {p : WholeHalf | 0<(p 0).val}≠0 := by
  intro hz
  have hA : ∀ᵐ p ∂wholeBareLaw, ¬0<(p 0).val := by
    rw [ae_iff]
    simpa only [not_not] using hz
  have hM : Measurable (fun p : WholeHalf=>p 0) := measurable_pi_apply 0
  have hSet : MeasurableSet {x : Response.ER.UnitInterval | 0 < x.val} :=
    measurableSet_lt measurable_const measurable_subtypeVal
  have hf : ∀ᵐ x ∂Measure.map (fun p : WholeHalf => p 0) wholeBareLaw, ¬ 0 < x.val :=
    (ae_map_iff hM.aemeasurable hSet.compl).2 hA
  have hL : Measure.map (fun p : WholeHalf=>p 0) wholeBareLaw=Boundary.prior.toMeasure :=
    wholeBareLaw_readField 0
  rw [hL] at hf
  have hI : (∫ p,positiveField p ∂Boundary.prior.toMeasure)=0 := by
    trans ∫ _ : Response.ER.UnitInterval, (0:ℝ) ∂Boundary.prior.toMeasure
    · apply integral_congr_ae
      filter_upwards [hf] with x hx
      simp [positiveField,hx]
    · simp
  linarith only [hI,true_positive_atom_high]

theorem edgeY_positive_mass : clauseBareLaw {p : BareTriple | 0<edgeY p}≠0 := by
  let S := {p : WholeHalf | 0<(p 0).val}
  have hS : MeasurableSet S := measurableSet_lt measurable_const halfField_measurable
  have e : {p : BareTriple | 0<edgeY p}=univ ×ˢ (S ×ˢ S) := by
    ext p
    change 0 < (p.2.1 0).val*(p.2.2 0).val ↔ p.1∈univ ∧ 0<(p.2.1 0).val ∧ 0<(p.2.2 0).val
    constructor
    · intro h
      refine ⟨mem_univ _,?_,?_⟩
      · by_contra! hh
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh (p.2.2 0).property.1)) h
      · by_contra! hh
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (p.2.1 0).property.1 hh)) h
    · rintro ⟨_,h1,h2⟩
      exact mul_pos h1 h2
  rw [e,clauseBareLaw,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
  exact mul_ne_zero halfField_positive_mass halfField_positive_mass

theorem actualCommonBare_live : actualCommonBare univ≠0 := by
  let w := fun p : BareTriple => ENNReal.ofReal (commonZeroWeight (edgeX p) (edgeY p))
  have hw : Measurable w := by
    unfold w commonZeroWeight
    exact ENNReal.measurable_ofReal.comp ((measurable_const.sub edgeX_measurable).mul
      (edgeY_measurable.mul (measurable_const.sub edgeY_measurable)))
  intro hz
  rw [actualCommonBare,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hz
  have he : ∀ᵐ p ∂clauseBareLaw, w p=0 := (lintegral_eq_zero_iff hw).mp hz
  apply edgeY_positive_mass
  have hN : ∀ᵐ p ∂clauseBareLaw, ¬0<edgeY p := by
    filter_upwards [he,edgeFields_interior] with p hp hI
    intro hP
    have hW : 0<commonZeroWeight (edgeX p) (edgeY p) :=
      mul_pos (sub_pos.mpr hI.1.2) (mul_pos hP (sub_pos.mpr hI.2.2))
    exact (ENNReal.ofReal_pos.mpr hW).ne' hp
  rw [ae_iff] at hN
  simpa only [not_not] using hN

#print axioms actualCommonBare_live
#print axioms actualCommonBare_le
#print axioms actualCommonBare_map_le
end Response.SATModel.ReverseReport


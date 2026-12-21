module

public import SATReverseSharedMass
@[expose] public section

/-! Lift the original report coupling after two different positive
tilts. An optimal common part is kept on the same sampled record;
only the leftover mass is coupled anew. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Filter
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

def positiveTilt (f : A → ℝ) : Measure A := μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem positiveTilt_mass {f : A → ℝ} (hf : Integrable f μ) (h0 : ∀ x,0≤f x) :
    (positiveTilt (μ:=μ) f) univ = ENNReal.ofReal (∫ x,f x ∂μ) := by
  unfold positiveTilt
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)).symm

theorem positiveTilt_integral {f g : A → ℝ} (hf : Measurable f) (h0 : ∀ x,0≤f x) :
    (∫ x,g x ∂positiveTilt (μ:=μ) f) = ∫ x,f x*g x ∂μ := by
  unfold positiveTilt
  have hfm : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf
  rw [integral_withDensity_eq_integral_toReal_smul hfm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only; rw [ENNReal.toReal_ofReal (h0 x),smul_eq_mul])

theorem positiveTilt_sum {f g : A → ℝ} (hf : Measurable f) (h0 : ∀ x,0≤f x)
    (h1 : ∀ x,0≤g x) :
    positiveTilt (μ:=μ) (fun x => f x+g x) = positiveTilt (μ:=μ) f+positiveTilt (μ:=μ) g := by
  unfold positiveTilt
  simp_rw [ENNReal.ofReal_add (h0 _) (h1 _)]
  exact withDensity_add_left (ENNReal.measurable_ofReal.comp hf) _

theorem changedTilt_coupling {f g y z : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable f μ) (hG : Integrable g μ) (h0 : ∀ x,0≤f x) (h1 : ∀ x,0≤g x)
    (hF1 : (∫ x,f x ∂μ)=1) (hG1 : (∫ x,g x ∂μ)=1)
    (hy : Measurable y) (hz : Measurable z)
    (hY : ∀ x,y x∈Icc 0 1) (hZ : ∀ x,z x∈Icc 0 1) :
    ∃ c : Measure (A × A), IsProbabilityMeasure c ∧
      Measure.map Prod.fst c=positiveTilt (μ:=μ) f ∧
      Measure.map Prod.snd c=positiveTilt (μ:=μ) g ∧
      (∫ p,|y p.1-z p.2| ∂c)≤
        (∫ x,f x*|y x-z x| ∂μ)+(∫ x,|f x-g x| ∂μ)/2 := by
  let q := fun x => min (f x) (g x)
  let L := fun x => f x-q x
  let R := fun x => g x-q x
  let m := positiveTilt (μ:=μ) q
  let l := positiveTilt (μ:=μ) L
  let r := positiveTilt (μ:=μ) R
  have hq0 (x : A) : 0≤q x := le_min (h0 x) (h1 x)
  have hL0 (x : A) : 0≤L x := sub_nonneg.mpr (min_le_left _ _)
  have hR0 (x : A) : 0≤R x := sub_nonneg.mpr (min_le_right _ _)
  have hqM : Measurable q := hf.min hg
  have hq : Integrable q μ := hF.mono' hqM.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hq0 x)]; exact min_le_left _ _)
  have hL : Integrable L μ := hF.sub hq
  have hR : Integrable R μ := hG.sub hq
  have heM : m univ=ENNReal.ofReal (∫ x,q x ∂μ) := positiveTilt_mass hq hq0
  have heL : l univ=ENNReal.ofReal (1-∫ x,q x ∂μ) := by
    rw [positiveTilt_mass hL hL0]; unfold L; rw [integral_sub hF hq,hF1]
  have heR : r univ=ENNReal.ofReal (1-∫ x,q x ∂μ) := by
    rw [positiveTilt_mass hR hR0]; unfold R; rw [integral_sub hG hq,hG1]
  let _ : IsFiniteMeasure m := ⟨heM ▸ ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure l := ⟨heL ▸ ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure r := ⟨heR ▸ ENNReal.ofReal_lt_top⟩
  have hf' : m+l=positiveTilt (μ:=μ) f := by
    rw [← positiveTilt_sum hqM hq0 hL0]
    congr 1; funext x; simp [L]
  have hg' : m+r=positiveTilt (μ:=μ) g := by
    rw [← positiveTilt_sum hqM hq0 hR0]
    congr 1; funext x; simp [R]
  have hq1 : (∫ x,q x ∂μ)≤1 := by
    rw [← hF1]
    exact integral_mono hq hF (fun x => min_le_left _ _)
  have hrMass : (l univ).toReal=(∫ x,|f x-g x| ∂μ)/2 := by
    have hAbs : (fun x => |f x-g x|)=fun x => L x+R x := by
      funext x
      rcases le_total (f x) (g x) with h|h
      · simp only [L,R,q,min_eq_left h,sub_self,zero_add,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      · simp only [L,R,q,min_eq_right h,sub_self,add_zero,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [heL,ENNReal.toReal_ofReal (sub_nonneg.mpr hq1),hAbs,integral_add hL hR]
    unfold L R
    rw [integral_sub hF hq,integral_sub hG hq,hF1,hG1]
    ring
  have hML : IsProbabilityMeasure (m+l) := ⟨by
    rw [hf',positiveTilt_mass hF h0,hF1,ENNReal.ofReal_one]⟩
  let c := sharedMassCoupling m l r
  have hc : IsProbabilityMeasure c := sharedMassCoupling_probability m l r (heL.trans heR.symm)
  refine ⟨c,hc,(sharedMassCoupling_fst m l r (heL.trans heR.symm)).trans hf',
    (sharedMassCoupling_snd m l r (heL.trans heR.symm)).trans hg',?_⟩
  have hDist := sharedMassCoupling_displacement m l r (heL.trans heR.symm) hy hz hY hZ
  change (∫ p,|y p.1-z p.2| ∂c)≤_
  rw [hrMass] at hDist
  refine hDist.trans (add_le_add ?_ le_rfl)
  rw [show (∫ p,|y p-z p| ∂m)=(∫ p,q p*|y p-z p| ∂μ) from positiveTilt_integral hqM hq0]
  have hDD (x : A) : |y x-z x|≤1 := abs_le.mpr
    ⟨by linarith only [(hY x).1,(hZ x).2],by linarith only [(hY x).2,(hZ x).1]⟩
  have hDDm : Measurable (fun x => |y x-z x|) := continuous_abs.measurable.comp (hy.sub hz)
  have hh {k : A → ℝ} (hk : Measurable k) (hi : Integrable k μ) (hK : ∀ x,0≤k x) :
      Integrable (fun x => k x*|y x-z x|) μ := by
    refine hi.mono' (hk.mul hDDm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hK x) (abs_nonneg _))]
    exact mul_le_of_le_one_right (hK x) (hDD x)
  exact integral_mono (hh hqM hq hq0) (hh hf hF h0)
    (fun x => mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))

#print axioms changedTilt_coupling
end Response.SATModel.ReverseReport


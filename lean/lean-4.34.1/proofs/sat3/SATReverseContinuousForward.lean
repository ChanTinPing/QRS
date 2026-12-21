module

public import Mathlib.MeasureTheory.Integral.Prod
public import SATReverseContinuousKL
public import SATReverseContinuousCoupling
@[expose] public section

/-! The true reciprocal boundary kernel and its continuous paired
forward score. All comparisons are under the actual forward cavity law
before choosing a tested secondary copy. -/
noncomputable section
open MeasureTheory Filter Set
namespace Response.SATModel.ReverseReport

abbrev InteriorField := Set.Ico (0:ℝ) 1

def fieldInverse (x : InteriorField) : ℝ := (1-x.val)⁻¹

def testB (x t : InteriorField) : ℝ := max (fieldInverse x) (fieldInverse t)

theorem fieldInverse_nonneg (x : InteriorField) : 0 ≤ fieldInverse x :=
  inv_nonneg.mpr (sub_nonneg.mpr x.property.2.le)

theorem fieldInverse_measurable : Measurable fieldInverse :=
  (measurable_const.sub measurable_subtypeVal).inv

variable {Z : Type*} [MeasurableSpace Z]
variable (μ : Measure Z)

def meanCompatCavity (y : Z → ℝ) (x : InteriorField) :=
  meanCompatInt μ y x.val

theorem meanCompatCavity_measurable [IsProbabilityMeasure μ] (y : Z → ℝ) (hy : Measurable y) :
    Measurable (meanCompatCavity μ y) := by
  have hM : Measurable (fun q : InteriorField × Z => (1-q.1.val*y q.2)⁻¹) :=
    (measurable_const.sub ((measurable_subtypeVal.comp measurable_fst).mul (hy.comp measurable_snd))).inv
  exact hM.stronglyMeasurable.integral_prod_right'.measurable

theorem meanCompatCavity_bounds [IsProbabilityMeasure μ] (y : Z → ℝ) (hy : Measurable y)
    (hb : ∀ᵐ z ∂μ,0≤y z ∧ y z≤1) (x : InteriorField) :
    meanCompatCavity μ y x ∈ Icc 1 (fieldInverse x) := by
  have hδ : 0 < 1-x.val := sub_pos.mpr x.property.2
  have he : x.val ≤ 1-(1-x.val) := by linarith
  refine ⟨meanCompatInt_one_le μ y hy hb hδ x.property.1 he,?_⟩
  have hi := compat_integrable μ y hy hb hδ x.property.1 he
  change (∫ z,(1-x.val*y z)⁻¹ ∂μ) ≤ _
  calc
    _ ≤ ∫ _z : Z,fieldInverse x ∂μ := by
      refine integral_mono_ae hi (integrable_const _) ?_
      filter_upwards [hb] with z hz
      exact inv_anti₀ hδ (sub_le_sub_left
        (mul_le_of_le_one_right x.property.1 hz.2) _)
    _ = _ := by simp

theorem meanCompatCavity_centered [IsProbabilityMeasure μ] (y z : Z → ℝ) (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ, (0 ≤ y ω ∧ y ω ≤ 1) ∧ (0 ≤ z ω ∧ z ω ≤ 1)) (x t : InteriorField) :
    |meanCompatCavity μ y x -
        (meanCompatCavity μ y t/meanCompatCavity μ z t)*meanCompatCavity μ z x| ≤
      2*(testB x t)^4*|x.val-t.val| *displacementInt μ y z := by
  let d := min (1-x.val) (1-t.val)
  have hd : 0 < d := lt_min (sub_pos.mpr x.property.2) (sub_pos.mpr t.property.2)
  have hx : x.val≤1-d := by have h := min_le_left (1-x.val) (1-t.val); linarith only [h]
  have ht : t.val≤1-d := by have h := min_le_right (1-x.val) (1-t.val); linarith only [h]
  have hd' : d⁻¹=testB x t := by
    unfold d testB fieldInverse
    rcases le_total (1-x.val) (1-t.val) with h|h
    · rw [min_eq_left h,max_eq_left (inv_anti₀ (sub_pos.mpr x.property.2) h)]
    · rw [min_eq_right h,max_eq_right (inv_anti₀ (sub_pos.mpr t.property.2) h)]
  simpa only [meanCompatCavity,hd'] using
    centered_meanCompatInt μ y z hy hz hb hd x.property.1 hx t.property.1 ht

theorem continuous_forward_fixed_center [IsProbabilityMeasure μ]
    (y z : Z → ℝ) (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ,(0≤y ω ∧ y ω≤1) ∧ (0≤z ω ∧ z ω≤1))
    (ξ : Measure InteriorField) [IsProbabilityMeasure ξ]
    (hH : Integrable fieldInverse ξ) (h8 : Integrable (fun x => (fieldInverse x)^8) ξ)
    (t : InteriorField) :
    let f := meanCompatCavity μ y
    let g := meanCompatCavity μ z
    (∫ x,paidRelativeDensity (f x) (g x) (∫ x,f x ∂ξ) (∫ x,g x ∂ξ) ∂ξ) ≤
      4*(∫ x,fieldInverse x ∂ξ)*
      (∫ x,(testB x t)^8*|x.val-t.val|^2 ∂ξ)*(displacementInt μ y z)^2 := by
  let f := meanCompatCavity μ y
  let g := meanCompatCavity μ z
  let F := ∫ x,f x ∂ξ
  let G := ∫ x,g x ∂ξ
  let D := displacementInt μ y z
  let a := f t/g t
  have hF (x : InteriorField) := meanCompatCavity_bounds μ y hy (hb.mono fun _ h => h.1) x
  have hG (x : InteriorField) := meanCompatCavity_bounds μ z hz (hb.mono fun _ h => h.2) x
  have hf := meanCompatCavity_measurable μ y hy
  have hg := meanCompatCavity_measurable μ z hz
  have hfi : Integrable f ξ := hH.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans (hF x).1)]
    exact (hF x).2)
  have hgi : Integrable g ξ := hH.mono' hg.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans (hG x).1)]
    exact (hG x).2)
  have hFi : 1 ≤ F := by
    exact (by simp : (1:ℝ) = ∫ _x : InteriorField,(1:ℝ) ∂ξ).trans_le
      (integral_mono (integrable_const _) hfi (fun x => (hF x).1))
  have hGi : 1 ≤ G := by
    exact (by simp : (1:ℝ) = ∫ _x : InteriorField,(1:ℝ) ∂ξ).trans_le
      (integral_mono (integrable_const _) hgi (fun x => (hG x).1))
  have hF0 : 0<F := (by norm_num : (0:ℝ)<1).trans_le hFi
  have hG0 : 0<G := (by norm_num : (0:ℝ)<1).trans_le hGi
  have hQ : Integrable (fun x => f x^2/g x) ξ := by
    refine h8.mono' ((hf.pow_const 2).div hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hg0 := (by norm_num : (0:ℝ)≤1).trans (hG x).1
    have hf0 := (by norm_num : (0:ℝ)≤1).trans (hF x).1
    have hH1 : 1 ≤ fieldInverse x :=
      (one_le_inv₀ (sub_pos.mpr x.property.2)).2 (sub_le_self 1 x.property.1)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hg0)]
    exact (div_le_self (sq_nonneg _) (hG x).1).trans
      ((pow_le_pow_left₀ hf0 (hF x).2 2).trans (pow_le_pow_right₀ hH1 (by norm_num)))
  have hK := continuous_paid_relative_entropy ξ hf hg hfi hgi
    (fun x => (by norm_num : (0:ℝ)<1).trans_le (hF x).1)
    (fun x => (by norm_num : (0:ℝ)<1).trans_le (hG x).1)
    hQ hF0 hG0 rfl rfl a
  let w := fun x : InteriorField => (testB x t)^8*|x.val-t.val|^2
  have hw0 (x : InteriorField) : 0 ≤ w x :=
    mul_nonneg (pow_nonneg ((fieldInverse_nonneg x).trans (le_max_left _ _)) 8) (sq_nonneg _)
  have hw : Integrable w ξ := by
    have hdiff : Measurable (fun x : InteriorField => x.val-t.val) :=
      measurable_subtypeVal.sub measurable_const
    have hdiffAbs : Measurable (fun x : InteriorField => |x.val-t.val|) := by
      simpa only [Real.norm_eq_abs] using hdiff.norm
    have hm := ((fieldInverse_measurable.max (measurable_const (a:=fieldInverse t))).pow_const 8).mul
      (hdiffAbs.pow_const 2)
    refine (h8.add (integrable_const ((fieldInverse t)^8))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hp : |x.val-t.val|≤1 := abs_le.mpr
      ⟨by linarith [x.property.1,t.property.2.le],by linarith [x.property.2.le,t.property.1]⟩
    have hx : (testB x t)^8 ≤ (fieldInverse x)^8+(fieldInverse t)^8 := by
      rcases le_total (fieldInverse x) (fieldInverse t) with h|h
      · unfold testB
        rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (fieldInverse_nonneg x) _)
      · unfold testB
        rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (fieldInverse_nonneg t) _)
    rw [Real.norm_eq_abs,abs_of_nonneg (hw0 x)]
    exact (mul_le_of_le_one_right (pow_nonneg ((fieldInverse_nonneg x).trans (le_max_left _ _)) _)
        (pow_le_one₀ (abs_nonneg _) hp)).trans hx
  have hComp (x : InteriorField) : (f x-a*g x)^2/g x ≤ (4*D^2)*w x := by
    calc
      _ ≤ (f x-a*g x)^2 := div_le_self (sq_nonneg _) (hG x).1
      _ = |f x-a*g x|^2 := (sq_abs _).symm
      _ ≤ (2*(testB x t)^4*|x.val-t.val| *D)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (meanCompatCavity_centered μ y z hy hz hb x t) _
      _ = _ := by unfold w; ring
  have he : Integrable (fun x => (f x-a*g x)^2/g x) ξ :=
    (hw.const_mul _).mono'
      ((((hf.sub (measurable_const.mul hg)).pow_const 2).div hg).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _)
          ((by norm_num : (0:ℝ)≤1).trans (hG x).1))]
        exact hComp x)
  have hE := integral_mono he (hw.const_mul (4*D^2)) hComp
  rw [integral_const_mul] at hE
  have hGF : G/F ≤ ∫ x,fieldInverse x ∂ξ :=
    (div_le_self hG0.le hFi).trans (integral_mono hgi hH (fun x => (hG x).2))
  have hI : 0 ≤ ∫ x,w x ∂ξ := integral_nonneg hw0
  change _ ≤ 4*(∫ x,fieldInverse x ∂ξ)*(∫ x,w x ∂ξ)*D^2
  refine hK.trans ?_
  calc
    _ ≤ (G/F)*((4*D^2)*(∫ x,w x ∂ξ)) := mul_le_mul_of_nonneg_left hE (div_nonneg hG0.le hF0.le)
    _ ≤ (∫ x,fieldInverse x ∂ξ)*((4*D^2)*(∫ x,w x ∂ξ)) :=
      mul_le_mul_of_nonneg_right hGF (mul_nonneg (by positivity) hI)
    _ = _ := by ring

#print axioms continuous_forward_fixed_center
end Response.SATModel.ReverseReport

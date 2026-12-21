module

public import Response.SATSign.FaceHighPointDual
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem invSqrt_le_inv (a : UnitInterval) (ha : 0<a.val) :
    (Real.sqrt a.val)⁻¹ ≤ invValue a := by
  unfold invValue
  apply inv_anti₀ ha
  exact (Real.le_sqrt a.property.1 a.property.1).2
    (by nlinarith only [mul_nonneg a.property.1 (sub_nonneg.2 a.property.2)])

theorem integrable_invSqrt (P : Law) (hP : Integrable invValue P.toMeasure)
    (hp : ∀ᵐ a ∂P.toMeasure,0<a.val) :
    Integrable (fun a:UnitInterval=>(Real.sqrt a.val)⁻¹) P.toMeasure := by
  apply hP.mono' (by fun_prop)
  filter_upwards [hp] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact invSqrt_le_inv a ha

noncomputable def actualPriceRaw {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ)
    (R : ℝ) (u : Input) : ℝ :=
  highRaw R (1-u.1.val) (fun i=>g i*(1-u.1.val)^t i) n I (1-u.2.val)

theorem actualPriceRaw_int {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ) (R : ℝ)
    {prior : Law} {P : ChannelLaw} (hCal : Calibrated prior P)
    (hI : Integrable invValue prior.toMeasure) (hA : ∀ᵐ a ∂prior.toMeasure,0<a.val) :
    Integrable (actualPriceRaw I g n t R) P.toMeasure := by
  let F (u : Input) := (Real.sqrt u.1.val)⁻¹
  let G (u : Input) := R*(Real.sqrt u.2.val-u.2.val)
  have hJ := integrable_invSqrt prior hI hA
  rw [← hCal.fst] at hJ
  have hF : Integrable F P.toMeasure := hJ.comp_measurable measurable_fst
  have hG : Continuous G := by unfold G; fun_prop
  have hG' (u : Input) : ‖G u‖≤|R| := by
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_,?_⟩)
    · linarith only [u.2.property.2,Real.sqrt_nonneg u.2.val]
    · have hB := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1)).2 (by norm_num; exact u.2.property.2)
      linarith only [hB,u.2.property.1]
  have hGF := hF.bdd_mul hG.measurable.aestronglyMeasurable (Eventually.of_forall hG')
  have hSum : Integrable (fun u:Input=>∑ i∈I,g i*(1-u.1.val)^t i*(1-u.2.val)^(n i+1)) P.toMeasure :=
    compact_int (by
      exact continuous_finsetSum _ fun i _=>by fun_prop)
  have he : actualPriceRaw I g n t R =
      fun u:Input=>G u*F u+∑ i∈I,g i*(1-u.1.val)^t i*(1-u.2.val)^(n i+1) := by
    funext u
    unfold actualPriceRaw highRaw highPressure G F
    simp only [sub_sub_cancel,div_eq_mul_inv]
    ring
  rw [he]
  exact hGF.add hSum

/-- Integrate a pair of certified pointwise prices on a measurable choice
set of *prior* survival values. No posterior-dependent branch index is
allowed. The coefficient with an inverse prior is charged only once. -/
theorem actualPrice_signed_bound {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ)
    {R : ℝ} (hR : 0≤R) {prior : Law} {P : ChannelLaw} (hCal : Calibrated prior P)
    (hI : Integrable invValue prior.toMeasure) (hA : ∀ᵐ a ∂prior.toMeasure,0<a.val)
    (U : Set UnitInterval) (hU : MeasurableSet U) (V : UnitInterval→ℝ) (hV : Continuous V)
    (h₁ : ∀ a∈U,0<a.val→∀ v∈Icc (0:ℝ) 1,
      highMesh (highPressure R (1-a.val)) (fun i=>max (g i) 0*(1-a.val)^t i) n I v≤V a)
    (h₂ : ∀ a∉U,0<a.val→
      R/(1+Real.sqrt a.val)+(∑ i∈I,max (g i) 0*(1-a.val)^t i)≤V a) :
    (∫ u,actualPriceRaw I g n t R u ∂P.toMeasure)≤∫ a:UnitInterval,(1-a.val)*V a ∂prior.toMeasure := by
  classical
  let W₂ (a : UnitInterval) := warningComplementTangent R (1-a.val)+(∑ i∈I,max (g i) 0*(1-a.val)^t i)
  let W (a : UnitInterval) := V a+(Uᶜ.indicator (fun b=>W₂ b-V b)) a
  have hW' : Measurable W₂ := by
    unfold W₂ warningComplementTangent
    exact (by fun_prop : Measurable (fun a:UnitInterval=>R/Real.sqrt (1-(1-a.val))-R/(2*(1-(1-a.val))))).add
      (Finset.measurable_sum I fun _ _=>by fun_prop)
  have hWI' : Integrable W₂ prior.toMeasure := by
    have hG : Integrable (fun a:UnitInterval=>∑ i∈I,max (g i) 0*(1-a.val)^t i) prior.toMeasure :=
      compact_int (continuous_finsetSum _ fun _ _=>by fun_prop)
    have hB := ((integrable_invSqrt prior hI hA).const_mul R).sub (hI.const_mul (R/2))
    have he : (fun a:UnitInterval=>R/Real.sqrt (1-(1-a.val))-R/(2*(1-(1-a.val))))=
        (fun a:UnitInterval=>R*(Real.sqrt a.val)⁻¹-(R/2)*invValue a) := by
      funext a
      simp only [sub_sub_cancel,invValue,div_eq_mul_inv,mul_inv_rev]
      ring
    convert hB.add hG using 1
    ext a
    change (R/Real.sqrt (1-(1-a.val))-R/(2*(1-(1-a.val))))+_ =
      (R*(Real.sqrt a.val)⁻¹-(R/2)*invValue a)+_
    rw [congrFun he a]
  have hV' : Integrable V prior.toMeasure := compact_int hV
  have hW : Measurable W := hV.measurable.add ((hW'.sub hV.measurable).indicator hU.compl)
  have hWI : Integrable W prior.toMeasure := hV'.add ((hWI'.sub hV').indicator hU.compl)
  apply highPrice_calibrated_cancel hCal hV.measurable hW (actualPriceRaw_int I g n t R hCal hI hA) hV' hWI
  have hPos : ∀ᵐ a:Input ∂P.toMeasure,0<a.1.val := by
    rw [← hCal.fst] at hA
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const measurable_subtypeVal)).1 hA
  filter_upwards [hPos] with a ha
  have hz : 1-a.1.val∈Ico (0:ℝ) 1 := ⟨sub_nonneg.2 a.1.property.2,by linarith⟩
  have hp : 1-a.2.val∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 a.2.property.2,sub_le_self _ a.2.property.1⟩
  have he : 1-a.2.val-(1-a.1.val)=a.1.val-a.2.val := by ring
  have hS : 1-(1-a.1.val)=a.1.val := by ring
  by_cases hu : a.1∈U
  · have h1 := highPricePoints_first I g n t hz.1 hp (h₁ a.1 hu ha)
    simpa only [actualPriceRaw,W,indicator_of_notMem (show a.1∉Uᶜ from not_not_intro hu),add_zero,he] using h1
  · have H : R/(1+Real.sqrt (1-(1-a.1.val)))+(∑ i∈I,max (g i) 0*(1-a.1.val)^t i)≤V a.1 := by
      rw [hS]
      exact h₂ a.1 hu ha
    have h2 := highPricePoints_second I g n t hR hz hp H
    simpa only [actualPriceRaw,W,W₂,indicator_of_mem (show a.1∈Uᶜ from hu),add_sub_cancel,he] using h2

end Response.SATSign

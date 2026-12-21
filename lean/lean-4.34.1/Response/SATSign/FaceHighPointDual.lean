module

public import Response.SATSign.FaceHighBridge
public import Response.SATSign.FaceHighCalibrated
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def warningComplementTangent (R z : ℝ) : ℝ :=
  R/Real.sqrt (1-z)-R/(2*(1-z))

/-- Complement price with an explicit zero-mean price correction. This
interface needs no regular conditional probabilities: the correction
coefficient only reads z, so it can be paid directly by calibration. -/
theorem highPressure_point_second {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n : ι→ℕ)
    {R z p : ℝ} (hR : 0≤R) (hz : z∈Ico (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1) :
    highRaw R z g n I p≤
      z*(R/(1+Real.sqrt (1-z))+(∑ i∈I,max (g i) 0))+
      (p-z)*(warningComplementTangent R z+(∑ i∈I,max (g i) 0)) := by
  let S := Real.sqrt (1-z)
  let T := Real.sqrt (1-p)
  have hS : 0<S := Real.sqrt_pos.2 (sub_pos.2 hz.2)
  have hS2 : S^2=1-z := Real.sq_sqrt (sub_pos.2 hz.2).le
  have hT2 : T^2=1-p := Real.sq_sqrt (sub_nonneg.2 hp.2)
  have hD : 0<2*S := by positivity
  have hSq : T≤S+(z-p)/(2*S) := by
    have h : T-S≤(z-p)/(2*S) := (le_div_iff₀ hD).2 (by nlinarith only [sq_nonneg (T-S),hS2,hT2])
    linarith only [h]
  have hC : highPressure R z*(T-(1-p))≤
      z*(R/(1+S))+(p-z)*warningComplementTangent R z := by
    have H := mul_le_mul_of_nonneg_left hSq (div_nonneg hR hS.le)
    have he : (R/S)*(S+(z-p)/(2*S))-(R/S)*(1-p)=
        z*(R/(1+S))+(p-z)*warningComplementTangent R z := by
      have hbase : (R/S)*(S-(1-z))=z*(R/(1+S)) := by
        have hZ : z=(1-S)*(1+S) := by nlinarith only [hS2]
        rw [←hS2,hZ]
        have hc : 0<1+S := by positivity
        field_simp [hS.ne',hc.ne']
      have hcorr : (R/S)*((z-p)/(2*S)+(p-z))=(p-z)*warningComplementTangent R z := by
        unfold warningComplementTangent
        change _=(p-z)*(R/S-R/(2*(1-z)))
        rw [←hS2]
        field_simp [hS.ne']
        ring
      rw [← hbase,← hcorr]
      ring
    change (R/S)*(T-(1-p))≤_
    rw [← he]
    linarith only [H]
  have hSum : (∑ i∈I,g i*p^(n i+1))≤p*(∑ i∈I,max (g i) 0) := by
    rw [mul_sum]
    refine sum_le_sum fun i _=>?_
    have hP : p^(n i+1)≤p := by
      simpa only [pow_one] using pow_le_pow_of_le_one hp.1 hp.2 (show 1≤n i+1 by omega)
    exact (mul_le_mul_of_nonneg_right (le_max_left (g i) 0) (pow_nonneg hp.1 _)).trans
      ((mul_le_mul_of_nonneg_left hP (le_max_right (g i) 0)).trans_eq (mul_comm _ _))
  unfold highRaw
  linarith only [hC,hSum]

theorem highPricePoints_first {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ)
    {R z p V : ℝ} (hz : 0≤z) (hp : p∈Icc (0:ℝ) 1)
    (hV : ∀ v∈Icc (0:ℝ) 1,
      highMesh (highPressure R z) (fun i=>max (g i) 0*z^t i) n I v≤V) :
    highRaw R z (fun i=>g i*z^t i) n I p≤z*V+(p-z)*V := by
  have hs : Real.sqrt (1-p)∈Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,(Real.sqrt_le_left (by norm_num)).2 (by linarith only [hp.1])⟩
  have H := highPressure_point I (fun i=>g i*z^t i) n R z hp
  have he (i : ι) : max (g i*z^t i) 0=max (g i) 0*z^t i := by
    simpa only [zero_mul] using (max_mul_of_nonneg (g i) (0:ℝ) (pow_nonneg hz (t i))).symm
  simp only [he] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (hV _ hs) hp.1).trans_eq (by ring))

theorem highPricePoints_second {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ)
    {R z p V : ℝ} (hR : 0≤R) (hz : z∈Ico (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1)
    (hV : R/(1+Real.sqrt (1-z))+(∑ i∈I,max (g i) 0*z^t i)≤V) :
    highRaw R z (fun i=>g i*z^t i) n I p≤
      z*V+(p-z)*(warningComplementTangent R z+(∑ i∈I,max (g i) 0*z^t i)) := by
  have he (i : ι) : max (g i*z^t i) 0=max (g i) 0*z^t i := by
    simpa only [zero_mul] using (max_mul_of_nonneg (g i) (0:ℝ) (pow_nonneg hz.1 (t i))).symm
  have H := highPressure_point_second I (fun i=>g i*z^t i) n hR hz hp
  simp only [he] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left hV hz.1) _)

/-- Cancel the whole chosen price, including its cell selector, only
against the prior coordinate of a genuinely calibrated input law. -/
theorem highPrice_calibrated_cancel {prior : Law} {P : ChannelLaw} (hCal : Calibrated prior P)
    {F : Input→ℝ} {V W : UnitInterval→ℝ}
    (hV : Measurable V) (hW : Measurable W)
    (hFW : Integrable F P.toMeasure)
    (hVI : Integrable V prior.toMeasure) (hWI : Integrable W prior.toMeasure)
    (h : ∀ᵐ u:Input ∂P.toMeasure,F u≤
      (1-u.1.val)*V u.1+(u.1.val-u.2.val)*W u.1) :
    (∫ u,F u ∂P.toMeasure)≤∫ a:UnitInterval,(1-a.val)*V a ∂prior.toMeasure := by
  let J (a : UnitInterval) := (1-a.val)*V a
  have hJ : Measurable J := (measurable_const.sub measurable_subtypeVal).mul hV
  have hJI : Integrable J prior.toMeasure := hVI.bdd_mul (measurable_const.sub measurable_subtypeVal).aestronglyMeasurable
    (c:=1) (Filter.Eventually.of_forall fun a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 a.property.2)]
      exact sub_le_self _ a.property.1)
  have hMap := hCal.fst
  have hJP : Integrable (fun u:Input=>J u.1) P.toMeasure := by
    rw [←hMap] at hJI
    exact hJI.comp_measurable measurable_fst
  have hWP : Integrable (fun u:Input=>W u.1) P.toMeasure := by
    rw [←hMap] at hWI
    exact hWI.comp_measurable measurable_fst
  have h1 : Integrable (fun u:Input=>u.1.val*W u.1) P.toMeasure :=
    hWP.bdd_mul (measurable_subtypeVal.comp measurable_fst).aestronglyMeasurable
      (c:=1) (Filter.Eventually.of_forall fun u=>by
        rw [Real.norm_eq_abs,abs_of_nonneg u.1.property.1]; exact u.1.property.2)
  have h2 : Integrable (fun u:Input=>u.2.val*W u.1) P.toMeasure :=
    hWP.bdd_mul (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
      (c:=1) (Filter.Eventually.of_forall fun u=>by
        rw [Real.norm_eq_abs,abs_of_nonneg u.2.property.1]; exact u.2.property.2)
  have hC : (∫ u:Input, (u.1.val-u.2.val)*W u.1 ∂P.toMeasure)=0 := by
    simp only [sub_mul]
    rw [integral_sub h1 h2,highCalibrated_weighted_projection hCal hW]
    have hF : Measurable (fun u:UnitInterval=>u.val*W u) := measurable_subtypeVal.mul hW
    rw [←hMap,integral_map_of_stronglyMeasurable measurable_fst hF.stronglyMeasurable,sub_self]
  have hI : Integrable (fun u:Input=>(u.1.val-u.2.val)*W u.1) P.toMeasure := by
    simp only [sub_mul]
    change Integrable ((fun u:Input=>u.1.val*W u.1)-(fun u:Input=>u.2.val*W u.1)) P.toMeasure
    exact h1.sub h2
  have H := integral_mono_ae hFW (hJP.add hI) h
  change _≤∫ u:Input,J u.1+((u.1.val-u.2.val)*W u.1) ∂P.toMeasure at H
  rw [integral_add hJP hI,hC,add_zero] at H
  change _≤∫ a:UnitInterval,J a ∂prior.toMeasure
  rw [←hMap,integral_map_of_stronglyMeasurable measurable_fst hJ.stronglyMeasurable]
  exact H

end Response.SATSign

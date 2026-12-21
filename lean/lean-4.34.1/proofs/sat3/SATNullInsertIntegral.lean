module

public import SATNullInsertDerivative
public import SATNullSchurThreeTail
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section

/-! Interchange the two inserted-report derivatives with the actual star integral. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory Set Filter
open scoped Topology

private theorem hasDerivAt_integral_of_compact {A Z : Type*} [MeasurableSpace A]
    [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    (μ : Measure A) [IsFiniteMeasure μ] (z : A→Z) (hz : Measurable z)
    (K : Set Z) (hK : IsCompact K) (hzK : ∀ a, z a∈K)
    {p u : ℝ} (hp : p∈Ioo (0:ℝ) u) {f g : ℝ×Z→ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfc : ContinuousOn f (Icc 0 u ×ˢ K)) (hgc : ContinuousOn g (Icc 0 u ×ˢ K))
    (hd : ∀ q∈Ioo (0:ℝ) u, ∀ w∈K, HasDerivAt (fun r => f (r,w)) (g (q,w)) q) :
    HasDerivAt (fun q => ∫ a, f (q,z a) ∂μ) (∫ a, g (p,z a) ∂μ) p := by
  have hC : IsCompact (Icc (0:ℝ) u ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C,hCf⟩ := hC.bddAbove_image hfc.norm
  obtain ⟨D,hCg⟩ := hC.bddAbove_image hgc.norm
  have hfM (q : ℝ) : Measurable (fun a => f (q,z a)) :=
    hf.comp (measurable_const.prodMk hz)
  have hgM : Measurable (fun a => g (p,z a)) :=
    hg.comp (measurable_const.prodMk hz)
  have hfI : Integrable (fun a => f (p,z a)) μ := by
    apply (integrable_const C).mono' (hfM p).aestronglyMeasurable
    exact Eventually.of_forall fun a => hCf (mem_image_of_mem _ ⟨⟨hp.1.le,hp.2.le⟩,hzK a⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hp.1 hp.2)
    (Eventually.of_forall fun q => (hfM q).aestronglyMeasurable) hfI hgM.aestronglyMeasurable
    (Eventually.of_forall fun a q hq => hCg (mem_image_of_mem _ ⟨⟨hq.1.le,hq.2.le⟩,hzK a⟩))
    (integrable_const D) (Eventually.of_forall fun a q hq => hd q hq (z a) (hzK a))).2

private abbrev InsertData := ℝ×ℝ×ℝ

private def insertBox : Set InsertData :=
  Icc (-1:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

private def dataMoment (x : ℝ) (j t : ℕ) (r : ℝ×InsertData) : ℝ :=
  nullInsertMoment r.2.1 r.2.2.1 r.2.2.2 x (j+2) t r.1

private def dataFirst (x : ℝ) (j t : ℕ) (r : ℝ×InsertData) : ℝ :=
  nullInsertFirst r.2.1 r.2.2.1 r.2.2.2 x j t r.1

private def dataSecond (x : ℝ) (j t : ℕ) (r : ℝ×InsertData) : ℝ :=
  nullInsertSecond r.2.1 r.2.2.1 r.2.2.2 x j t r.1

private theorem dataMoment_meas (x : ℝ) (j t : ℕ) : Measurable (dataMoment x j t) := by
  unfold dataMoment nullInsertMoment nullInsertMap nullInsertDen
  fun_prop

private theorem dataFirst_meas (x : ℝ) (j t : ℕ) : Measurable (dataFirst x j t) := by
  unfold dataFirst nullInsertFirst nullInsertMap nullInsertDen
  fun_prop

private theorem dataSecond_meas (x : ℝ) (j t : ℕ) : Measurable (dataSecond x j t) := by
  unfold dataSecond nullInsertSecond nullInsertMap nullInsertDen
  fun_prop

private theorem dataDen_pos {q : ℝ} (hq : q∈Ico (0:ℝ) 1) {z : InsertData} (hz : z∈insertBox) :
    0<nullInsertDen z.2.2 q :=
  sub_pos.mpr ((mul_le_of_le_one_right hq.1 hz.2.2.2).trans_lt hq.2)

private theorem data_continuousOn {x u : ℝ} (hx : x∈Ico (0:ℝ) 1) (hu : u<1) (j t : ℕ) :
    ContinuousOn (dataMoment x j t) (Icc 0 u ×ˢ insertBox) ∧
      ContinuousOn (dataFirst x j t) (Icc 0 u ×ˢ insertBox) ∧
      ContinuousOn (dataSecond x j t) (Icc 0 u ×ˢ insertBox) := by
  let K := Icc (0:ℝ) u ×ˢ insertBox
  let D (r : ℝ×InsertData) := nullInsertDen r.2.2.2 r.1
  let E (r : ℝ×InsertData) := nullInsertDen r.2.2.2 x
  let G (r : ℝ×InsertData) := nullInsertMap r.2.1 r.2.2.1 r.2.2.2 r.1
  let H (r : ℝ×InsertData) := nullInsertMap r.2.1 r.2.2.1 r.2.2.2 x
  let J (r : ℝ×InsertData) := r.2.2.1+r.2.1*r.2.2.2
  have hD : ContinuousOn D K := by unfold D nullInsertDen; fun_prop
  have hE : ContinuousOn E K := by unfold E nullInsertDen; fun_prop
  have hD₀ (r) (hr : r∈K) : D r≠0 := (dataDen_pos ⟨hr.1.1,hr.1.2.trans_lt hu⟩ hr.2).ne'
  have hE₀ (r) (hr : r∈K) : E r≠0 := (dataDen_pos hx hr.2).ne'
  have hG : ContinuousOn G K := (show ContinuousOn (fun r : ℝ×InsertData => r.2.1+r.2.2.1*r.1) K by
    fun_prop).div hD hD₀
  have hH : ContinuousOn H K := (show ContinuousOn (fun r : ℝ×InsertData => r.2.1+r.2.2.1*x) K by
    fun_prop).div hE hE₀
  have hJ : ContinuousOn J K := by unfold J; fun_prop
  have hK : ContinuousOn (fun r => (H r)^t/E r) K := (hH.pow t).div hE hE₀
  have hV : ContinuousOn (fun r : ℝ×InsertData => -r.2.2.2) K := by fun_prop
  have hL : ContinuousOn (fun r => ((j:ℝ)+2)*J r/D r) K :=
    (continuousOn_const.mul hJ).div hD hD₀
  have hQ : ContinuousOn (fun r => ((j:ℝ)+2)*((j:ℝ)+1)*(J r)^2/(D r)^3) K :=
    (continuousOn_const.mul (hJ.pow 2)).div (hD.pow 3) (fun r hr => pow_ne_zero 3 (hD₀ r hr))
  exact ⟨(hD.mul (hG.pow (j+2))).mul hK,
    ((hV.mul (hG.pow (j+2))).add (hL.mul (hG.pow (j+1)))).mul hK, (hQ.mul (hG.pow j)).mul hK⟩

set_option maxHeartbeats 800000 in
private theorem data_integral_deriv2 {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (z : A→InsertData) (hz : Measurable z)
    (hzK : ∀ a, z a∈insertBox) {x p : ℝ} (hx : x∈Ico (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (j t : ℕ) :
    deriv (deriv (fun q => ∫ a, dataMoment x j t (q,z a) ∂μ)) p =
      ∫ a, dataSecond x j t (p,z a) ∂μ := by
  obtain ⟨u,hpu,hu⟩ := exists_between hp.2
  have hp' : p∈Ioo (0:ℝ) u := ⟨hp.1,hpu⟩
  have hK : IsCompact insertBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hF,hG,hH⟩ := data_continuousOn hx hu j t
  have h₁ (q : ℝ) (hq : q∈Ioo (0:ℝ) u) :
      HasDerivAt (fun r => ∫ a, dataMoment x j t (r,z a) ∂μ)
        (∫ a, dataFirst x j t (q,z a) ∂μ) q :=
    hasDerivAt_integral_of_compact μ z hz insertBox hK hzK hq
      (dataMoment_meas x j t) (dataFirst_meas x j t) hF hG (fun r hr w hw => by
        unfold dataMoment dataFirst
        exact nullInsertMoment_hasDerivAt w.1 w.2.1 w.2.2 x r j t
          (dataDen_pos ⟨hr.1.le,hr.2.trans hu⟩ hw).ne')
  have h₂ : HasDerivAt (fun r => ∫ a, dataFirst x j t (r,z a) ∂μ)
      (∫ a, dataSecond x j t (p,z a) ∂μ) p :=
    hasDerivAt_integral_of_compact μ z hz insertBox hK hzK hp'
      (dataFirst_meas x j t) (dataSecond_meas x j t) hG hH (fun r hr w hw => by
        unfold dataFirst dataSecond
        exact nullInsertFirst_hasDerivAt w.1 w.2.1 w.2.2 x r j t
          (dataDen_pos ⟨hr.1.le,hr.2.trans hu⟩ hw).ne')
  refine (h₂.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioo_mem_nhds hp'.1 hp'.2] with q hq
  exact (h₁ q hq).deriv

open Response.SAT

private def priorInsertData (aligned : Bool) (a : Input) : InsertData :=
  let U := (nullPriorValues a).1
  let V := (nullPriorValues a).2
  if aligned then (U,1-U-V,V) else (V,-V,V)

private theorem priorInsertData_meas (aligned : Bool) : Measurable (priorInsertData aligned) := by
  have hU := measurable_fst.comp nullPriorValues_meas
  have hV := measurable_snd.comp nullPriorValues_meas
  cases aligned
  · exact hV.prodMk (hV.neg.prodMk hV)
  · exact hU.prodMk (((measurable_const.sub hU).sub hV).prodMk hV)

private theorem priorInsertData_mem (aligned : Bool) (a : Input) :
    priorInsertData aligned a∈insertBox := by
  let U := (report a.1 a.2).val
  let V := (nullOrientation a).val
  have hU : U∈Icc (0:ℝ) 1 := (report a.1 a.2).property
  have hV : V∈Icc (0:ℝ) 1 := (nullOrientation a).property
  cases aligned
  · change (V,-V,V)∈insertBox
    exact ⟨⟨by linarith only [hV.1],hV.2⟩,⟨by linarith only [hV.2],by linarith only [hV.1]⟩,hV⟩
  · change (U,1-U-V,V)∈insertBox
    exact ⟨⟨by linarith only [hU.1],hU.2⟩,⟨by linarith only [hU.2,hV.2],
      by linarith only [hU.1,hV.1]⟩,hV⟩

/-- Differentiate the tilted inserted moment twice under the actual
selected two-arm measure, in either orientation. -/
theorem nullPriorInsert_deriv2 (aligned : Bool) {x p : ℝ} (hx : x∈Ico (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (j t : ℕ) :
    deriv (deriv (fun q => ∫ a : Input,
      let U := (nullPriorValues a).1
      let V := (nullPriorValues a).2
      if aligned then nullInsertMoment U (1-U-V) V x (j+2) t q
      else nullInsertMoment V (-V) V x (j+2) t q ∂nullPriorArms)) p =
    ∫ a : Input,
      let U := (nullPriorValues a).1
      let V := (nullPriorValues a).2
      if aligned then nullInsertSecond U (1-U-V) V x j t p
      else nullInsertSecond V (-V) V x j t p ∂nullPriorArms := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  cases aligned
  · exact data_integral_deriv2 nullPriorArms _ (priorInsertData_meas false) (priorInsertData_mem false) hx hp j t
  · exact data_integral_deriv2 nullPriorArms _ (priorInsertData_meas true) (priorInsertData_mem true) hx hp j t

end Response.SATSign

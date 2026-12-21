module

public import SATNullSchurThree
@[expose] public section

/-! A direct bound on the actual order-three response at the last scalar cells. -/

noncomputable section
namespace Response.SATSign
open Set MeasureTheory
open Response.ER (UnitInterval)
open Response.SAT
open SATModel.Boundary (regular stationary in_box)
local notation "P" => SATModel.Boundary.prior
local notation "d₀" => SATModel.Boundary.rate

def nullSchurThreeRead (q U V : ℝ) : ℝ :=
  let d := 1-(1-q)*V
  let z := (1-V)/d
  let u := q*(1-U)/d
  z^3*nullSchurP₃ u+(1-z)^3*nullSchurP₃ z

private theorem nullSchurThreeRead_meas (q : ℝ) :
    Measurable (fun x : ℝ × ℝ => nullSchurThreeRead q x.1 x.2) := by
  let d (x : ℝ×ℝ) := 1-(1-q)*x.2
  let z (x : ℝ×ℝ) := (1-x.2)/d x
  let u (x : ℝ×ℝ) := q*(1-x.1)/d x
  have hd : Measurable d := measurable_const.sub (measurable_const.mul measurable_snd)
  have hz : Measurable z := (measurable_const.sub measurable_snd).div hd
  have hu : Measurable u := (measurable_const.mul (measurable_const.sub measurable_fst)).div hd
  have hP : Measurable (nullSchurP₃ (K:=ℝ)) := by
    unfold nullSchurP₃
    exact (((measurable_const.add (measurable_const.mul measurable_id)).sub
      (measurable_const.mul (measurable_id.pow_const (2:ℕ)))).add
      (measurable_const.mul (measurable_id.pow_const (3:ℕ)))).div measurable_const
  have hA : Measurable (fun x=> (z x)^3*nullSchurP₃ (u x)) :=
    (hz.pow_const (3:ℕ)).mul (hP.comp hu)
  have hz' : Measurable (fun x=>1-z x) := measurable_const.sub hz
  have hB : Measurable (fun x=> (1-z x)^3*nullSchurP₃ (z x)) :=
    (hz'.pow_const (3:ℕ)).mul (hP.comp hz)
  exact hA.add hB

private theorem nullP₃_bounds {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    0≤nullSchurP₃ x ∧ nullSchurP₃ x≤0.25+1.16*x := by
  have hs : x^2≤x := by rw [pow_two]; exact mul_le_of_le_one_left hx.1 hx.2
  have hc : x^3≤x^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg x) hx.2
  unfold nullSchurP₃
  constructor
  · linarith only [hs,hx.1,pow_nonneg hx.1 3]
  · linarith only [hc,sq_nonneg x]

private theorem nullSchurThreeRead_bounds {q U V : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hU : U∈Icc (0:ℝ) 1) (hV : V∈Ico (0:ℝ) 1) :
    0≤nullSchurThreeRead q U V ∧
      nullSchurThreeRead q U V≤0.25+0.41*q*(V/(1-V))+1.16*q := by
  let d := 1-(1-q)*V
  let z := (1-V)/d
  let u := q*(1-U)/d
  have hd : 1-V≤d := by unfold d; nlinarith only [mul_nonneg hq.1 hV.1]
  have hd₀ : 0<d := (sub_pos.mpr hV.2).trans_le hd
  have hz : z∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hV.2.le) hd₀.le, (div_le_one hd₀).mpr hd⟩
  have hqd : q≤d := by unfold d; nlinarith only [mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hV.2.le)]
  have hu : u∈Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hU.2)) hd₀.le,
    (div_le_one hd₀).mpr ((mul_le_of_le_one_right hq.1 (sub_le_self _ hU.1)).trans hqd)⟩
  have hu' : u≤1-z+q := by
    have he : u=1-z+q*(1-U-V)/d := by unfold u z d; field_simp [show 1-(1-q)*V≠0 by exact hd₀.ne']; ring
    rw [he]
    have h := (div_le_iff₀ hd₀).mpr (mul_le_mul_of_nonneg_left (show 1-U-V≤d by linarith only [hU.1, hd]) hq.1)
    linarith only [h]
  have hz' : 1-z=q*V/d := by
    change 1-(1-V)/d=q*V/d
    field_simp [hd₀.ne']
    unfold d
    ring
  have hv : z*(1-z)≤q*(V/(1-V)) := by
    calc
      _ ≤ 1-z := mul_le_of_le_one_left (sub_nonneg.mpr hz.2) hz.2
      _ = _ := hz'
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (mul_nonneg hq.1 hV.1) (sub_pos.mpr hV.2) hd
  have hP := add_le_add (mul_le_mul_of_nonneg_left (nullP₃_bounds hu).2 (pow_nonneg hz.1 3))
    (mul_le_mul_of_nonneg_left (nullP₃_bounds hz).2 (pow_nonneg (sub_nonneg.mpr hz.2) 3))
  have hZu := mul_le_mul_of_nonneg_left hu' (pow_nonneg hz.1 3)
  have hZq := mul_le_mul_of_nonneg_right (pow_le_one₀ hz.1 hz.2 (n:=3)) hq.1
  have hZs : z^2+(1-z)^2≤1 := by nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have hZC := mul_le_mul_of_nonneg_left hZs (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
  change 0≤z^3*nullSchurP₃ u+(1-z)^3*nullSchurP₃ z ∧ _
  constructor
  · exact add_nonneg (mul_nonneg (pow_nonneg hz.1 _) (nullP₃_bounds hu).1)
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (nullP₃_bounds hz).1)
  · change z^3*nullSchurP₃ u+(1-z)^3*nullSchurP₃ z≤_
    nlinarith only [hP,hZu,hZq,hZC,hv]

def nullPriorArms := independent (armPrior d₀ P) (armPrior d₀ P)
def nullOrientation (p : Input) : UnitInterval := report p.2 p.1

theorem nullOrientation_meas : Measurable nullOrientation :=
  report_meas.comp (show Measurable (fun p : Input=>p.swap) by fun_prop)

def nullPriorValues (p : Input) : ℝ×ℝ :=
  ((report p.1 p.2).val, (nullOrientation p).val)

theorem nullPriorValues_meas : Measurable nullPriorValues := by
  have hU : Measurable (fun p : Input => (report p.1 p.2).val) := measurable_subtypeVal.comp report_meas
  have hV : Measurable (fun p : Input => (nullOrientation p).val) := measurable_subtypeVal.comp nullOrientation_meas
  unfold nullPriorValues
  exact hU.prodMk hV

private def nullPriorRead (q : ℝ) : Input → ℝ :=
  (fun x : ℝ×ℝ => nullSchurThreeRead q x.1 x.2) ∘ nullPriorValues

private theorem nullPriorRead_meas (q : ℝ) : Measurable (nullPriorRead q) := by
  unfold nullPriorRead
  exact (nullSchurThreeRead_meas q).comp nullPriorValues_meas

theorem nullOrientation_map : nullPriorArms.map nullOrientation = SATModel.Boundary.prior.toMeasure := by
  have hswap : MeasurePreserving Prod.swap nullPriorArms nullPriorArms := Measure.measurePreserving_swap
  calc
    _ = (nullPriorArms.map Prod.swap).map (Function.uncurry report) :=
      (Measure.map_map report_meas hswap.measurable).symm
    _ = (scalar d₀ P).toMeasure := by rw [hswap.map_eq]; rfl
    _ = _ := congrArg (fun ρ : Response.ER.Law=>ρ.toMeasure) stationary

def nullSchurThreeResponse (q : ℝ) : ℝ :=
  ∫ p : Input, nullPriorRead q p ∂nullPriorArms

theorem nullOrientation_ae : ∀ᵐ p ∂nullPriorArms, (nullOrientation p).val<1 := by
  apply (ae_map_iff nullOrientation_meas.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp
  rw [nullOrientation_map]
  exact regular.1

theorem nullSchurThreeRead_integrable {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    Integrable (fun p : Input=>nullSchurThreeRead q (nullPriorValues p).1 (nullPriorValues p).2)
      nullPriorArms := by
  let g (x : UnitInterval) := (1-x.val)⁻¹
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  have hg : Measurable g := by unfold g; fun_prop
  have hI : Integrable (fun p=>g (nullOrientation p)) nullPriorArms := by
    apply (integrable_map_measure hg.aestronglyMeasurable nullOrientation_meas.aemeasurable).mp
    rw [nullOrientation_map]
    exact regular.2
  let B (p : Input) := 0.25+0.41*q*g (nullOrientation p)+1.16*q
  have hB : Integrable B nullPriorArms :=
    ((integrable_const _).add (hI.const_mul _)).add (integrable_const _)
  change Integrable (nullPriorRead q) nullPriorArms
  apply hB.mono' (nullPriorRead_meas q).aestronglyMeasurable
  filter_upwards [nullOrientation_ae] with p hp
  let V := (nullOrientation p).val
  obtain ⟨h₀,h₁⟩ := nullSchurThreeRead_bounds hq (report p.1 p.2).property
    (show V∈Ico (0:ℝ) 1 from ⟨(nullOrientation p).property.1,hp⟩)
  change ‖nullSchurThreeRead q (report p.1 p.2).val V‖≤B p
  rw [Real.norm_of_nonneg h₀]
  have hV : V/(1-V)≤g (nullOrientation p) := by
    unfold g
    rw [← one_div]
    exact div_le_div_of_nonneg_right (nullOrientation p).property.2 (sub_nonneg.mpr hp.le)
  have hM := mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num : (0:ℝ)≤0.41) hq.1)
  unfold B
  linarith only [h₁,hM]

set_option maxHeartbeats 1000000 in
/-- The final scalar interval needs no approximation of the two-arm law. -/
theorem nullSchurThreeResponse_tail {q : ℝ} (hq : q∈Icc (0:ℝ) 0.008) : nullSchurThreeResponse q ≤ 0.277 := by
  let g (x : UnitInterval) := x.val/(1-x.val)
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  have hg : Measurable g := by unfold g; fun_prop
  have hI : Integrable g SATModel.Boundary.prior.toMeasure := by
    apply (regular.2.sub (integrable_const (1:ℝ))).congr
    filter_upwards [regular.1] with x hx
    change (1-x.val)⁻¹-1=x.val/(1-x.val)
    field_simp [(sub_pos.mpr hx).ne']
    ring
  have hG : (∫ x, g x ∂SATModel.Boundary.prior.toMeasure) ≤ 4 := by
    have he : g =ᵐ[SATModel.Boundary.prior.toMeasure] (fun x=> (1-x.val)⁻¹-1) := by
      filter_upwards [regular.1] with x hx
      unfold g
      field_simp [(sub_pos.mpr hx).ne']
      ring
    rw [integral_congr_ae he, integral_sub regular.2 (integrable_const _), integral_const, probReal_univ, one_smul]
    have hc := in_box.2.2
    change (∫ x : UnitInterval, (1-x.val)⁻¹ ∂SATModel.Boundary.prior.toMeasure) ≤ 5 at hc
    linarith only [hc]
  have hC : Integrable (fun p=>g (nullOrientation p)) nullPriorArms := by
    apply (integrable_map_measure hg.aestronglyMeasurable nullOrientation_meas.aemeasurable).mp
    rwa [nullOrientation_map]
  have hG₀ : (∫ p, g (nullOrientation p) ∂nullPriorArms)≤4 := by
    rwa [← integral_map nullOrientation_meas.aemeasurable hg.aestronglyMeasurable, nullOrientation_map]
  let F := nullPriorRead q
  have hF : Measurable F := nullPriorRead_meas q
  have hB : ∀ᵐ p ∂nullPriorArms, 0≤F p ∧ F p≤0.25+0.41*q*g (nullOrientation p)+1.16*q := by
    filter_upwards [nullOrientation_ae] with p hp
    exact nullSchurThreeRead_bounds (q:=q) (U:=(report p.1 p.2).val) (V:=(nullOrientation p).val)
      ⟨hq.1,hq.2.trans (by norm_num)⟩ (report p.1 p.2).property ⟨(nullOrientation p).property.1,hp⟩
  have hQ : Integrable (fun p=>0.25+0.41*q*g (nullOrientation p)+1.16*q) nullPriorArms :=
    ((integrable_const _).add (hC.const_mul _)).add (integrable_const _)
  have hFI : Integrable F nullPriorArms := hQ.mono' hF.aestronglyMeasurable (hB.mono fun _ hb=>by
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2)
  have h := integral_mono_ae hFI hQ (hB.mono fun _ hb=>hb.2)
  have hI₀ : Integrable (fun _ : Input=>(0.25:ℝ)) nullPriorArms := integrable_const _
  have hI₁ : Integrable (fun _ : Input=>(1.16:ℝ)*q) nullPriorArms := integrable_const _
  have hsum := integral_add (hI₀.add (hC.const_mul (0.41*q))) hI₁
  have hsum₀ := integral_add hI₀ (hC.const_mul (0.41*q))
  simp only [Pi.add_apply] at hsum hsum₀
  rw [hsum, hsum₀,
    integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
  have hp := mul_le_mul_of_nonneg_left hG₀ (mul_nonneg (by norm_num : (0:ℝ)≤0.41) hq.1)
  change nullSchurThreeResponse q≤_ at h
  linarith only [h, hp, hq.2]

end Response.SATSign

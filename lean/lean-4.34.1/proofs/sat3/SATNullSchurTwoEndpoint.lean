module

public import SATNullSchurTwo
public import SATNullSchurThreeTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! The endpoint of the true selected order-two Schur response. -/

noncomputable section
namespace Response.SATSign
open Set MeasureTheory Filter
open scoped Topology
open Response.ER (UnitInterval)
open Response.SAT
open SATModel.Boundary (regular in_box)
local notation "P" => SATModel.Boundary.prior

def nullSchurP₂ (x : ℝ) : ℝ := 1-0.602*x+0.215*x^2

theorem nullSchurTwoP_eq (p : ℝ) :
    nullSchurTwoP p=0.9999*nullSchurP₂ (1-p) := by
  unfold nullSchurTwoP nullSchurP₂
  norm_num

def nullSchurTwoRead (q U V : ℝ) : ℝ :=
  let d := 1-(1-q)*V
  let z := (1-V)/d
  let u := q*(1-U)/d
  ((1-U)*z^2/d)*nullSchurP₂ u+(q*V^2*(1-V)/d^3)*nullSchurP₂ z

private theorem nullSchurP₂_bounds {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    0≤nullSchurP₂ x ∧ nullSchurP₂ x≤1 := by
  have hs : x^2≤x := by rw [pow_two]; exact mul_le_of_le_one_left hx.1 hx.2
  unfold nullSchurP₂
  constructor <;> nlinarith only [hx.1,hx.2,hs,sq_nonneg x]

private theorem nullSchurTwoRead_bounds {q U V : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hU : U∈Icc (0:ℝ) 1) (hV : V∈Ico (0:ℝ) 1) :
    0≤nullSchurTwoRead q U V ∧ nullSchurTwoRead q U V≤(1-V)⁻¹ := by
  let d := 1-(1-q)*V
  let z := (1-V)/d
  let u := q*(1-U)/d
  have hv₀ : 0<1-V := sub_pos.mpr hV.2
  have hd : 1-V≤d := by unfold d; nlinarith only [mul_nonneg hq.1 hV.1]
  have hd₀ : 0<d := hv₀.trans_le hd
  have hz : z∈Icc (0:ℝ) 1 := ⟨div_nonneg hv₀.le hd₀.le, (div_le_one hd₀).mpr hd⟩
  have hqd : q≤d := by unfold d; nlinarith only [mul_nonneg (sub_nonneg.mpr hq.2) hv₀.le]
  have hu : u∈Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hU.2)) hd₀.le,
    (div_le_one hd₀).mpr ((mul_le_of_le_one_right hq.1 (sub_le_self _ hU.1)).trans hqd)⟩
  have hA : (1-U)*z^2/d = z^3*((1-U)/(1-V)) := by
    unfold z
    field_simp [hd₀.ne',hv₀.ne']
  have hz' : 1-z=q*V/d := by
    change 1-(1-V)/d=q*V/d
    field_simp [hd₀.ne']
    unfold d
    ring
  have hB : q*V^2*(1-V)/d^3 = (1-z)*z^2*(V/(1-V)) := by
    rw [hz']
    unfold z
    field_simp [hd₀.ne',hv₀.ne']
  have hR (x : ℝ) (hx : 0≤x) (hx' : x≤1) (y : ℝ) (hy : 0≤y) (hy' : y≤1) :
      0≤x/(1-V)*y ∧ x/(1-V)*y≤(1-V)⁻¹ := by
    refine ⟨mul_nonneg (div_nonneg hx hv₀.le) hy, ?_⟩
    refine (mul_le_of_le_one_right (div_nonneg hx hv₀.le) hy').trans ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_right hx' hv₀.le
  obtain ⟨hAu,hAu'⟩ := hR (1-U) (sub_nonneg.mpr hU.2) (sub_le_self _ hU.1)
    (nullSchurP₂ u) (nullSchurP₂_bounds hu).1 (nullSchurP₂_bounds hu).2
  obtain ⟨hBz,hBz'⟩ := hR V hV.1 hV.2.le
    (nullSchurP₂ z) (nullSchurP₂_bounds hz).1 (nullSchurP₂_bounds hz).2
  change 0≤((1-U)*z^2/d)*nullSchurP₂ u+(q*V^2*(1-V)/d^3)*nullSchurP₂ z ∧
    ((1-U)*z^2/d)*nullSchurP₂ u+(q*V^2*(1-V)/d^3)*nullSchurP₂ z≤(1-V)⁻¹
  rw [hA,hB, mul_assoc (z^3), mul_assoc ((1-z)*z^2)]
  refine ⟨add_nonneg (mul_nonneg (pow_nonneg hz.1 3) hAu)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (sq_nonneg z)) hBz), ?_⟩
  calc
    _ ≤ z^3*(1-V)⁻¹+(1-z)*z^2*(1-V)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left hAu' (pow_nonneg hz.1 3))
        (mul_le_mul_of_nonneg_left hBz' (mul_nonneg (sub_nonneg.mpr hz.2) (sq_nonneg z)))
    _ = z^2*(1-V)⁻¹ := by ring
    _ ≤ _ := mul_le_of_le_one_left (inv_nonneg.mpr hv₀.le) (pow_le_one₀ hz.1 hz.2)

private theorem nullSchurTwoRead_meas (q : ℝ) :
    Measurable (fun x : ℝ×ℝ => nullSchurTwoRead q x.1 x.2) := by
  let d (x : ℝ×ℝ) := 1-(1-q)*x.2
  let z (x : ℝ×ℝ) := (1-x.2)/d x
  let u (x : ℝ×ℝ) := q*(1-x.1)/d x
  have hd : Measurable d := measurable_const.sub (measurable_const.mul measurable_snd)
  have hz : Measurable z := (measurable_const.sub measurable_snd).div hd
  have hu : Measurable u := (measurable_const.mul (measurable_const.sub measurable_fst)).div hd
  have hP : Measurable nullSchurP₂ := by unfold nullSchurP₂; fun_prop
  have hA : Measurable (fun x : ℝ×ℝ => (1-x.1)*(z x)^2/d x) :=
    ((measurable_const.sub measurable_fst).mul (hz.pow_const (2:ℕ))).div hd
  have hB : Measurable (fun x : ℝ×ℝ => q*x.2^2*(1-x.2)/(d x)^3) :=
    ((measurable_const.mul (measurable_snd.pow_const (2:ℕ))).mul
      (measurable_const.sub measurable_snd)).div (hd.pow_const (3:ℕ))
  exact (hA.mul (hP.comp hu)).add (hB.mul (hP.comp hz))

private theorem nullSchurTwoRead_continuousAt_zero {U V : ℝ} (hV : V<1) :
    ContinuousAt (fun q : ℝ => nullSchurTwoRead q U V) 0 := by
  let d (q : ℝ) := 1-(1-q)*V
  let z (q : ℝ) := (1-V)/d q
  let u (q : ℝ) := q*(1-U)/d q
  have hD : d 0≠0 := by simpa [d] using (sub_pos.mpr hV).ne'
  have hd : ContinuousAt d 0 := by unfold d; fun_prop
  have hz : ContinuousAt z 0 := continuousAt_const.div hd hD
  have hu : ContinuousAt u 0 := (continuousAt_id.mul continuousAt_const).div hd hD
  have hP : Continuous nullSchurP₂ := by unfold nullSchurP₂; fun_prop
  have hA : ContinuousAt (fun q : ℝ => (1-U)*(z q)^2/d q) 0 :=
    (continuousAt_const.mul (hz.pow 2)).div hd hD
  have hnum : ContinuousAt (fun q : ℝ => q * V^2 * (1-V)) 0 :=
    (continuousAt_id.mul continuousAt_const).mul continuousAt_const
  have hden : ContinuousAt (fun q : ℝ => (d q)^3) 0 := hd.pow 3
  have hden0 : (fun q : ℝ => (d q)^3) 0 ≠ 0 := pow_ne_zero 3 hD
  have hB : ContinuousAt (fun q : ℝ => q*V^2*(1-V)/(d q)^3) 0 := hnum.div hden hden0
  exact (hA.mul (hP.continuousAt.comp hu)).add (hB.mul (hP.continuousAt.comp hz))

private def twoRead (q : ℝ) : Input→ℝ :=
  (fun x : ℝ×ℝ => nullSchurTwoRead q x.1 x.2) ∘ nullPriorValues

private theorem twoRead_meas (q : ℝ) : Measurable (twoRead q) := by
  unfold twoRead
  exact (nullSchurTwoRead_meas q).comp nullPriorValues_meas

def nullSchurTwoResponse (q : ℝ) : ℝ := ∫ p : Input, twoRead q p ∂nullPriorArms

private def twoMajorant (p : Input) : ℝ := (1-(nullOrientation p).val)⁻¹

private theorem twoMajorant_integ : Integrable twoMajorant nullPriorArms := by
  let g (x : UnitInterval) := (1-x.val)⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  change Integrable (fun p => g (nullOrientation p)) nullPriorArms
  apply (integrable_map_measure hg.aestronglyMeasurable nullOrientation_meas.aemeasurable).mp
  rw [nullOrientation_map]
  exact regular.2

private theorem twoV_lt : ∀ᵐ p ∂nullPriorArms, (nullOrientation p).val<1 := by
  apply (ae_map_iff nullOrientation_meas.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp
  rw [nullOrientation_map]
  exact regular.1

private theorem twoRead_bound {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    ∀ᵐ p ∂nullPriorArms, 0≤twoRead q p ∧ twoRead q p≤twoMajorant p := by
  filter_upwards [twoV_lt] with p hp
  exact nullSchurTwoRead_bounds hq (report p.1 p.2).property ⟨(nullOrientation p).property.1,hp⟩

theorem nullSchurTwoRead_integrable {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    Integrable (fun p : Input=>nullSchurTwoRead q (nullPriorValues p).1 (nullPriorValues p).2)
      nullPriorArms := by
  change Integrable (twoRead q) nullPriorArms
  exact twoMajorant_integ.mono' (twoRead_meas q).aestronglyMeasurable
    ((twoRead_bound hq).mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)

/-- The actual response lies below the selected inverse-moment budget. -/
theorem nullSchurTwoResponse_le {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    nullSchurTwoResponse q≤5 := by
  have hB := twoRead_bound hq
  have hI : Integrable (twoRead q) nullPriorArms := nullSchurTwoRead_integrable hq
  refine (integral_mono_ae hI twoMajorant_integ (hB.mono fun _ h => h.2)).trans ?_
  let g (x : UnitInterval) := (1-x.val)⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  change (∫ p, g (nullOrientation p) ∂nullPriorArms)≤5
  rw [← integral_map nullOrientation_meas.aemeasurable hg.aestronglyMeasurable, nullOrientation_map]
  exact in_box.2.2

/-- The selected response is continuous at the endpoint of its physical interval. -/
theorem nullSchurTwoResponse_tendsto_endpoint :
    Tendsto nullSchurTwoResponse (nhdsWithin 0 (Icc (0:ℝ) 1)) (𝓝 (nullSchurTwoResponse 0)) := by
  change Tendsto (fun q => ∫ p : Input, twoRead q p ∂nullPriorArms) _ _
  refine tendsto_integral_filter_of_dominated_convergence twoMajorant
    (Eventually.of_forall fun q => (twoRead_meas q).aestronglyMeasurable) ?_
    twoMajorant_integ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [twoRead_bound hq] with p hp
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2
  · filter_upwards [twoV_lt] with p hp
    exact (nullSchurTwoRead_continuousAt_zero hp).continuousWithinAt

end Response.SATSign

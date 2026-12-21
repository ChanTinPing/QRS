module

public import SATReverseSpineMobius
public import SATReverseSpineGeometric
public import SATReverseMobiusIntegrated
@[expose] public section

/-! Close the physical signed spine Hellinger estimate using its exact
.999 nonnegative derivative envelope. This covers the paired variable
layers; clause-side orphan layers have their separate finite fees. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Real Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

def continuousCoeff (T : LeafMobius) := (T.a,T.b,T.c,T.d)

theorem physicalSlotCoeff_measurable :
    Measurable (fun p : SpineSlot => continuousCoeff (physicalSignedSlot p.1 p.2)) := by
  have hT (b : Bool) : Measurable (fun z : SpineEnv => continuousCoeff (physicalSignedSlot b z)) := by
    cases b
    · unfold physicalSignedSlot continuousCoeff slopePairAt positiveSign fieldU fieldV fieldC fieldW
      simp only [Bool.false_eq_true, ite_false]
      fun_prop
    · unfold physicalSignedSlot continuousCoeff slopePairAt negativeSign fieldV fieldW
      simp only [ite_true]
      fun_prop
  have he : (fun p : SpineSlot => continuousCoeff (physicalSignedSlot p.1 p.2)) =
      (fun p : SpineSlot => if p.1=true then
         continuousCoeff (physicalSignedSlot true p.2) else continuousCoeff (physicalSignedSlot false p.2)) := by
    funext p
    rcases p with ⟨b,z⟩
    cases b <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_singleton true |>.preimage measurable_fst)
    ((hT true).comp measurable_snd) ((hT false).comp measurable_snd)

theorem spineCoeff_measurable (n : ℕ) : Measurable (fun p : Spine n => continuousCoeff (spineMobius n p)) := by
  induction n with
  | zero => change Measurable (fun _ : Spine 0 => continuousCoeff LeafMobius.id); exact measurable_const
  | succ n ih =>
    let u := fun p : SpineSlot × Spine n => continuousCoeff (spineMobius n p.2)
    let v := fun p : SpineSlot × Spine n => continuousCoeff (physicalSignedSlot p.1.1 p.1.2)
    have hu : Measurable u := ih.comp measurable_snd
    have hv : Measurable v := physicalSlotCoeff_measurable.comp measurable_fst
    change Measurable (fun p : SpineSlot × Spine n =>
      ((u p).1*(v p).1+(u p).2.1*(v p).2.2.1,
        (u p).1*(v p).2.1+(u p).2.1*(v p).2.2.2,
        (u p).2.2.1*(v p).1+(u p).2.2.2*(v p).2.2.1,
        (u p).2.2.1*(v p).2.1+(u p).2.2.2*(v p).2.2.2))
    exact ((hu.fst.mul hv.fst).add (hu.snd.fst.mul hv.snd.snd.fst)).prodMk
      (((hu.fst.mul hv.snd.fst).add (hu.snd.fst.mul hv.snd.snd.snd)).prodMk
        (((hu.snd.snd.fst.mul hv.fst).add (hu.snd.snd.snd.mul hv.snd.snd.fst)).prodMk
          ((hu.snd.snd.fst.mul hv.snd.fst).add (hu.snd.snd.snd.mul hv.snd.snd.snd))))

theorem realSpine_derivative_paid :
    ∃ η : ℝ,0<η ∧ ∀ n : ℕ,∀ x∈Ioo (0:ℝ) 1,
      let F := fun p : Spine n =>
        (spineMobius n p).slope x^2*max 0 (twoEndFee η ((spineMobius n p).eval x))
      Integrable F (spineLaw n) ∧
        (∫ p,F p ∂spineLaw n)≤(999/1000:ℝ)^n*twoEndFee η x := by
  obtain ⟨η,hη,h⟩ := conditionalSpine_geometric
  refine ⟨η,hη,fun n x hx => ?_⟩
  let G := fun p : Spine n =>
    (spineMobius n p).slope x^2*max 0 (twoEndFee η ((spineMobius n p).eval x))
  have hG0 (p : Spine n) : 0≤G p := mul_nonneg (sq_nonneg _) (le_max_left _ _)
  let a := fun p : Spine n => (spineMobius n p).a
  let b := fun p : Spine n => (spineMobius n p).b
  let c := fun p : Spine n => (spineMobius n p).c
  let d := fun p : Spine n => (spineMobius n p).d
  let e := fun p => c p*x+d p
  have hc := spineCoeff_measurable n
  have ha : Measurable a := hc.fst
  have hb : Measurable b := hc.snd.fst
  have hc' : Measurable c := hc.snd.snd.fst
  have hd : Measurable d := hc.snd.snd.snd
  have he : Measurable e := (hc'.mul_const _).add hd
  have hs : Measurable (fun p => (spineMobius n p).slope x) :=
    ((ha.mul hd).sub (hb.mul hc')).div (he.pow_const 2)
  have hf : Measurable (fun p => (spineMobius n p).eval x) :=
    ((ha.mul_const _).add hb).div he
  have hG : Measurable G := by
    have hee : Measurable (twoEndFee η) := by unfold twoEndFee; fun_prop
    exact (hs.pow_const 2).mul (measurable_const.max (hee.comp hf))
  let x' : UnitInterval := ⟨x,Ioo_subset_Icc_self hx⟩
  have hEq : (fun p => ENNReal.ofReal (G p)) =ᵐ[spineLaw n]
      fun p => spineSquare n x' p*ennEndWeight η (spineOut n x' p) := by
    filter_upwards [spineGood_ae n] with p hp
    have hb := spine_coupled_eq n p hp x' hx.2
    rw [hb.2,ennEndWeight,← ENNReal.ofReal_mul (sq_nonneg _)]
    unfold G trueEndWeight witnessWeight twoEndFee
    change ENNReal.ofReal ((spineMobius n p).slope x^2 *
      max 0 ((1-(spineMobius n p).eval x)⁻¹+η/(spineMobius n p).eval x)) = _
    have hE : (spineMobius n p).eval x=(spineOut n x' p).val := hb.1
    have hVal := (spineOut n x' p).property
    rw [hE,max_eq_right (add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hVal.2))
      (div_nonneg hη.le hVal.1))]
  have h0 := h n x' hx
  rw [← lintegral_congr_ae hEq] at h0
  have hB : (999/1000:ℝ≥0∞)^n*ennEndWeight η x' =
      ENNReal.ofReal ((999/1000:ℝ)^n*twoEndFee η x) := by
    unfold ennEndWeight trueEndWeight witnessWeight twoEndFee
    rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<1000),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  rw [hB] at h0
  have hi : Integrable G (spineLaw n) := by
    refine ⟨hG.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    have he' : (fun p => ‖G p‖ₑ)=fun p => ENNReal.ofReal (G p) :=
      funext fun p => Real.eNorm_eq_ofReal (hG0 p)
    rw [he']
    exact h0.trans_lt ENNReal.ofReal_lt_top
  have hb0 : 0≤(999/1000:ℝ)^n*twoEndFee η x :=
    mul_nonneg (pow_nonneg (by norm_num) _) (trueEndWeight_nonneg hη.le hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hG0)] at h0
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb0).1 h0⟩

#print axioms realSpine_derivative_paid
end Response.SATModel.ReverseReport


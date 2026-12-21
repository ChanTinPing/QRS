module

public import SATEnergyActualFrontierMobius
public import SATEnergyTrueShapeVariance
public import SATEnergyProductRefreshLaw
@[expose] public section

/-! Endpoint secants on the same actual finite shape do not cost more
than the average of the physical square derivatives at those endpoints.
Efron--Stein charges these measured responses, not independent copies of
the root's entire computation. -/
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER
namespace Response.SATModel.EnergyBridge

def fixedLeafSquare (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (l : ShapeLeaves n s) : ℝ≥0∞ :=
  ENNReal.ofReal ((fixedPhysicalLeafSlope n s v l)^2)

theorem fixedMarkedEnvironment_measurable (d : ℕ) (s : BareShape (d+1)) (j : ShapeSlot d s) :
    Measurable (fun y => fixedMarkedEnvironment d s y j) := by
  have h (b : Bool) : Measurable (fun y : ShapeSlot d s→UnitInterval => fixedSlotArm d s y b) :=
    Measurable.of_eval (fun i => (measurable_pi_apply (⟨b,i,false⟩ : ShapeSlot d s)).prodMk
      (measurable_pi_apply (⟨b,i,true⟩ : ShapeSlot d s)))
  exact (measurable_pi_apply ⟨j.1,j.2.1,!j.2.2⟩).prodMk
    (((physicalArmApart_measurable j.2.1).comp (h j.1)).prodMk (physicalArm_meas.comp (h (!j.1))))

theorem fixedLeafSquare_measurable (n : ℕ) (s : BareShape n) (l : ShapeLeaves n s) :
    Measurable (fun v => fixedLeafSquare n s v l) := by
  induction n with
  | zero =>
    change Measurable (fun _ : ShapeLeaves 0 s→UnitInterval => ENNReal.ofReal ((1:ℝ)^2))
    exact measurable_const
  | succ n ih =>
    let y := fixedChildField n s
    have hy : Measurable y := Measurable.of_eval (fun j =>
      (windowField_meas n).comp ((fixedWindow_measurable n (slotShape n s j)).comp
        (Measurable.of_eval (fun i => measurable_pi_apply (⟨j,i⟩ : ShapeLeaves (n+1) s)))))
    let T := ShapeLeaves (n+1) s→UnitInterval
    let m : T→UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) :=
      fun v => (y v l.1,fixedMarkedEnvironment n s (y v) l.1)
    have h₁ : Measurable (fun v : T => y v l.1) := (measurable_pi_apply l.1).comp hy
    have h₂ : Measurable (fun v : T => fixedMarkedEnvironment n s (y v) l.1) :=
      (fixedMarkedEnvironment_measurable n s l.1).comp hy
    have hm : Measurable m := h₁.prodMk h₂
    have hA : Measurable ((fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
        actualSlotSquare l.1.1 p.1 p.2) ∘ m) := (actualSlotSquare_measurable l.1.1).comp hm
    have hB : Measurable (fun v : ShapeLeaves (n+1) s→UnitInterval =>
        fixedLeafSquare n (slotShape n s l.1) (fun i => v ⟨l.1,i⟩) l.2) :=
      (ih (slotShape n s l.1) l.2).comp (Measurable.of_eval (fun _ => measurable_pi_apply _))
    have he (v : ShapeLeaves (n+1) s→UnitInterval) : fixedLeafSquare (n+1) s v l =
        actualSlotSquare l.1.1 (y v l.1) (fixedMarkedEnvironment n s (y v) l.1) *
        fixedLeafSquare n (slotShape n s l.1) (fun i => v ⟨l.1,i⟩) l.2 := by
      unfold fixedLeafSquare actualSlotSquare
      conv_lhs => rw [fixedPhysicalLeafSlope]
      rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    rw [show (fun v => fixedLeafSquare (n+1) s v l) =
      (fun v => actualSlotSquare l.1.1 (y v l.1) (fixedMarkedEnvironment n s (y v) l.1) *
        fixedLeafSquare n (slotShape n s l.1) (fun i => v ⟨l.1,i⟩) l.2) from funext he]
    exact hA.mul hB

theorem actual_fixedLeaf_secant (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (l : ShapeLeaves n s) (x : UnitInterval) (hv : ∀ i,(v i).val<1) (hx : x.val<1) :
    (fixedRootScalar n s v-fixedRootScalar n s (Function.update v l x))^2 ≤
      ((fixedPhysicalLeafSlope n s v l)^2 + (fixedPhysicalLeafSlope n s (Function.update v l x) l)^2)/2 := by
  obtain ⟨T,hT⟩ := actual_fixedLeaf_path n s v l hv
  obtain ⟨hA,hEval,hDer⟩ := hT (v l) (hv l)
  obtain ⟨hB,hEval',hDer'⟩ := hT x hx
  have he : Function.update v l (v l)=v := by
    funext i
    by_cases h : i=l
    · subst i
      simp
    · rw [Function.update_of_ne h]
  rw [he] at hEval hDer
  have h := LeafMobius.secant_sq_le T (v l).val x.val hA hB
  rw [hEval,hEval',hDer,hDer'] at h
  have hS : ((v l).val-x.val)^2≤1 := by
    have l₁ : -1≤(v l).val-x.val := by linarith only [(v l).property.1,x.property.2]
    have l₂ : (v l).val-x.val≤1 := by linarith only [(v l).property.2,x.property.1]
    nlinarith [mul_nonneg (show 0≤(v l).val-x.val+1 by linarith only [l₁])
      (show 0≤1-((v l).val-x.val) by linarith only [l₂])]
  refine h.trans ?_
  have hNN := add_nonneg (sq_nonneg (fixedPhysicalLeafSlope n s v l))
    (sq_nonneg (fixedPhysicalLeafSlope n s (Function.update v l x) l))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS hNN)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by rw [one_mul])

theorem fixedShape_effect_le_slope (n : ℕ) (s : BareShape n) (i : ShapeLeaves n s) :
    ENNReal.ofReal (physicalEffect Response.SATModel.Boundary.prior.toMeasure (fixedRootScalar n s) i) ≤
      ∫⁻ v,fixedLeafSquare n s v i ∂fixedFrontier n s := by
  let P := Response.SATModel.Boundary.prior.toMeasure
  let V := fixedFrontier n s
  let T := V.prod P
  let f := fixedRootScalar n s
  let U := fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval => Function.update p.1 i p.2
  let D := fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval => (f p.1-f (U p))^2
  let E := fun v => fixedLeafSquare n s v i
  have hU : MeasurePreserving U T V := physicalProd_refresh_preserving P i
  have hF := fixedRootScalar_measurable n s
  have hK := fixedRootScalar_bound n s
  have hDm : Measurable D := ((hF.comp measurable_fst).sub (hF.comp hU.measurable)).pow_const _
  have hDi : Integrable D T := by
    refine uniformBound_integrable T D hDm (K:=4) (fun p => ?_)
    unfold D
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hK _) (hK _))) 2).trans_eq (by norm_num)
  change ENNReal.ofReal (∫ v,∫ x,D (v,x) ∂P ∂V)≤_
  rw [← integral_prod _ hDi,ofReal_integral_eq_lintegral_ofReal hDi (.of_forall fun _ => sq_nonneg _)]
  have hE : Measurable E := fixedLeafSquare_measurable n s i
  have he : ∀ᵐ p ∂T,ENNReal.ofReal (D p)≤(E p.1+E (U p))*(2:ℝ≥0∞)⁻¹ := by
    have h₁ := (Measure.quasiMeasurePreserving_fst (μ:=V) (ν:=P)).ae (fixedFrontier_ae_ltOne n s)
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=V) (ν:=P)).ae
      Response.SATModel.Boundary.in_box.2.1.1
    filter_upwards [h₁,h₂] with p hp hx
    have h := ENNReal.ofReal_le_ofReal (actual_fixedLeaf_secant n s p.1 i p.2 hp hx)
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ)),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_ofNat,div_eq_mul_inv] at h
    exact h
  refine (lintegral_mono_ae he).trans_eq ?_
  have hM : Measurable (fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval => E p.1+E (U p)) :=
    (hE.comp measurable_fst).add (hE.comp hU.measurable)
  have hE' : Measurable (fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval => E p.1) :=
    hE.comp measurable_fst
  have hp : (∫⁻ p : (ShapeLeaves n s→UnitInterval)×UnitInterval,E p.1 ∂T) = ∫⁻ v,E v ∂V :=
    (measurePreserving_fst (μ:=V) (ν:=P)).lintegral_comp hE
  have hq : (∫⁻ p,E (U p) ∂T)=∫⁻ v,E v ∂V := hU.lintegral_comp hE
  have hs : (∫⁻ p,(E p.1+E (U p)) ∂T) = (∫⁻ v,E v ∂V)+(∫⁻ v,E v ∂V) :=
    (lintegral_add_left (μ:=T) hE' (fun p => E (U p))).trans (congrArg₂ (·+·) hp hq)
  change (∫⁻ p,(E p.1+E (U p))*(2:ℝ≥0∞)⁻¹ ∂T)=∫⁻ v,E v ∂V
  rw [lintegral_mul_const _ hM,hs,← two_mul,mul_comm (2:ℝ≥0∞),mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

#print axioms fixedLeafSquare_measurable
#print axioms actual_fixedLeaf_secant
#print axioms fixedShape_effect_le_slope
end Response.SATModel.EnergyBridge

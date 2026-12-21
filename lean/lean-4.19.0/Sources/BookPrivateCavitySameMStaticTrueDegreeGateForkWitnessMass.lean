module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalFork
public import BookPrivateCavitySameMStaticTrueDegreeGateForkPool
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.PriorityClockLaw MeasureTheory Set intervalIntegral
open scoped Classical BigOperators ENNReal Interval
noncomputable section

theorem degree_gate_model_Q_benchmark (h t : ℝ) (hh : 0≤h) (ht : 0≤t) :
    degreeGateModelQ h t=benchmark h t := by
  rw [benchmark_eq_exp (by positivity)]
  unfold degreeGateModelQ
  congr 1
  ring

theorem degree_gate_model_clock_integral (h : ℝ) (hh : 0<h) :
    (∫⁻ t, ENNReal.ofReal ((degreeGateModelQ h t)^2) ∂clockMeasure) =
      ENNReal.ofReal (degreeGatePriorityPrimitive h 1) := by
  let f (t : ℝ) := (degreeGateModelQ h t)^2
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    have ht₀ := ht.1
    have hp : 0<1+2*h*t := by positivity
    have hAff : Continuous (fun t : ℝ=>1+2*h*t) := by fun_prop
    exact (((hAff.continuousAt.log hp.ne').div_const 2).neg.rexp.pow 2).continuousWithinAt
  have hI : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc (by norm_num)
  have hExpect : (∫ t in (0:ℝ)..1,f t)=degreeGatePriorityPrimitive h 1 := by
    have hEq : (∫ t in (0:ℝ)..1,f t)=∫ t in (0:ℝ)..1,(benchmark h t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      simp [f,degree_gate_model_Q_benchmark h t hh.le ht.1]
    have hhOne : degreeGateChainMass h 1 1=(∫ t in (0:ℝ)..1,(benchmark h t)^2) := by
      simp [degreeGateChainMass]
    rw [hEq,←hhOne]
    rw [degree_gate_chain_mass_closed h hh 1 1 (by norm_num)]
    norm_num
  change (∫⁻ t, ENNReal.ofReal (f t) ∂clockMeasure) = _
  rw [←hExpect,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  symm
  exact ofReal_integral_eq_lintegral_ofReal hI.1
    (Filter.Eventually.of_forall (fun _=>sq_nonneg _))

theorem degree_gate_actual_fork_integral (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (s h H : ℝ) (hh : 0<h) (hH : 0≤H) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    let V := degreeGateVisitWords U e m n
    let A := {x : ↥P→ℝ |
      let C := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
      DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1}
    ∃ k, k≤m.1.length ∧ k≤n.1.length ∧ P.card=(m.1.length-k)+(n.1.length-k)+k ∧
      (∫⁻ y in A, ENNReal.ofReal (H^V.card *
        (degreeGateModelQ h s * ∏ q : ↥P,(degreeGateModelQ h (y q))^2))
        ∂(Measure.pi fun _ : ↥P=>clockMeasure)) ≤
      ENNReal.ofReal (H^V.card*degreeGateModelQ h s*
        degreeGateForkMass h (m.1.length-k) (n.1.length-k) k 1) := by
  intro U P V A
  obtain ⟨k,hkm,hkn,E,hE⟩ := degree_gate_actual_fork_slot_equiv T d e p m n hm hn
  let l := m.1.length-k
  let r := n.1.length-k
  let I := DegreeGateForkSlots k l r
  let F := MeasurableEquiv.piCongrLeft (fun _ : ↥P=>ℝ) E
  have hF := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ↥P=>clockMeasure) E
  have hCardP : P.card=l+r+k := by
    rw [←Fintype.card_coe,←Fintype.card_congr E,degree_gate_fork_slots_card]
  refine ⟨k,hkm,hkn,hCardP,?_⟩
  let C (x : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
  have hC (q : DegreeGateWordOffer) : Measurable (fun x=>C x q) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) q
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable C (fun _=>s) m.1 hC measurable_const).inter
      (degree_gate_positive_spine_measurable C (fun _=>s) n.1 hC measurable_const)
  let W (t : ℝ) := ENNReal.ofReal ((degreeGateModelQ h t)^2)
  have hW : Measurable W := by unfold W degreeGateModelQ; fun_prop
  let B := F ⁻¹' A
  have hB : MeasurableSet B := hA.preimage F.measurable
  let β := ENNReal.ofReal (H^V.card*degreeGateModelQ h s)
  have hMul : ∀ y : ↥P→ℝ,ENNReal.ofReal (H^V.card *
      (degreeGateModelQ h s * ∏ q : ↥P, (degreeGateModelQ h (y q))^2)) =
      β*∏ q : ↥P,W (y q) := by
    intro y
    rw [←mul_assoc,ENNReal.ofReal_mul (by unfold degreeGateModelQ; positivity),ENNReal.ofReal_prod_of_nonneg]
    intro i _
    exact sq_nonneg _
  simp_rw [hMul]
  have hPW : Measurable (fun y : ↥P→ℝ=>∏ q : ↥P,W (y q)) :=
    Finset.measurable_prod _ (fun q _=>hW.comp (measurable_pi_apply q))
  rw [lintegral_const_mul β hPW,←hF.setLIntegral_comp_preimage hA hPW]
  have hApply (x : I→ℝ) (i : I) : F x (E i)=x i :=
    MeasurableEquiv.piCongrLeft_apply_apply E (β:=fun _ : ↥P=>ℝ) x i
  have hProd (x : I→ℝ) : (∏ q : ↥P,W (F x q)) = ∏ i : I,W (x i) :=
    Fintype.prod_equiv E.symm _ _ (fun q=>by
      obtain ⟨i,rfl⟩ := E.surjective q
      rw [Equiv.symm_apply_apply]
      exact congrArg W (hApply x i))
  change β*(∫⁻ a in B,∏ q : ↥P,W (F a q) ∂(Measure.pi fun _ : I=>clockMeasure)) ≤ _
  simp_rw [hProd]
  have hDom (x : I→ℝ) (hx : x∈B) (hX : Function.Injective x) :
      x∈rankingEvent (degreeGateForkSchedules k l r) := by
    apply degree_gate_fork_schedule_cover
    · have hX' : Function.Injective (F x) := by
        intro a b hEq
        obtain ⟨i,rfl⟩ := E.surjective a
        obtain ⟨j,rfl⟩ := E.surjective b
        rw [hApply,hApply] at hEq
        exact congrArg E (hX hEq)
      have hE' := hE (F x) s hx.1 hx.2 hX'
      have he : F x∘E=x := by
        funext i
        exact hApply x i
      rwa [he] at hE'
    · exact hX
  have hInt := degree_gate_model_clock_integral h hh
  have hp : 0<degreeGatePriorityPrimitive h 1 := by
    unfold degreeGatePriorityPrimitive
    apply div_pos _ (by positivity)
    apply Real.log_pos
    nlinarith
  have hOrder := degree_gate_weighted_schedules_upper clockMeasure
    (degree_gate_fork_slots_card k l r) W hW
    (by rw [hInt]; exact (ENNReal.ofReal_pos.mpr hp).ne')
    (by rw [hInt]; exact ENNReal.ofReal_ne_top) B hB _ hDom
  have hCard : ((degreeGateForkSchedules k l r).card:ℝ≥0∞)≤((l+r).choose l:ℝ≥0∞) := by
    exact_mod_cast degree_gate_fork_schedule_card k l r
  have hUpper := (mul_le_mul_left' (hOrder.trans (mul_le_mul_left'
    (mul_le_mul_right' hCard _) _)) β)
  change β*(∫⁻ a in B,∏ i : I,W (a i) ∂(Measure.pi fun _ : I=>clockMeasure)) ≤ _
  refine hUpper.trans_eq ?_
  rw [hInt,degree_gate_shared_trunk_fork_mass h hh l r k 1 (by norm_num),
    degree_gate_chain_mass_closed h hh _ 1 (by norm_num)]
  have hβ : 0≤H^V.card*degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  conv_rhs => rw [ENNReal.ofReal_mul hβ]
  have hNum : 0≤((l+r).choose l:ℝ) := by positivity
  rw [ENNReal.ofReal_mul hNum,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow hp.le,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  simp only [ENNReal.div_eq_inv_mul]
  rw [show k+(l+r)=l+r+k by omega]
  dsimp [β]
  ac_rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

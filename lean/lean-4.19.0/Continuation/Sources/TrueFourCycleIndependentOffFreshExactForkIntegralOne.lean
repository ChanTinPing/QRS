module

public import TrueFourCycleIndependentOffFreshActualForkSlotEquivExact
public import BookPrivateCavitySameMStaticTrueDegreeGateForkWitnessMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.PriorityClockLaw MeasureTheory Set intervalIntegral
open scoped Classical BigOperators ENNReal Interval
noncomputable section

theorem off_fresh_exact_fork_integral_one (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (h : ℝ) (hh : 0<h) :
    let s : ℝ := 1
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    let A := {x : ↥P→ℝ |
      let C := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
      DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1}
    ∃ k, k≤m.1.length ∧ k≤n.1.length ∧ P.card=(m.1.length-k)+(n.1.length-k)+k ∧
      (∫⁻ y in A, ENNReal.ofReal (degreeGateModelQ h s * ∏ q : ↥P,(degreeGateModelQ h (y q))^2)
        ∂(Measure.pi fun _ : ↥P=>clockMeasure)) =
      ENNReal.ofReal (degreeGateModelQ h s*
        degreeGateForkMass h (m.1.length-k) (n.1.length-k) k 1) := by
  intro s U P A
  obtain ⟨k,hkm,hkn,E,hE⟩ := off_fresh_actual_fork_slot_equiv_exact T d e p m n hm hn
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
  let β := ENNReal.ofReal (degreeGateModelQ h s)
  have hMul : ∀ y : ↥P→ℝ,ENNReal.ofReal (degreeGateModelQ h s * ∏ q : ↥P, (degreeGateModelQ h (y q))^2) =
      β*∏ q : ↥P,W (y q) := by
    intro y
    rw [ENNReal.ofReal_mul (by unfold degreeGateModelQ; positivity),ENNReal.ofReal_prod_of_nonneg]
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
  change β*(∫⁻ a in B,∏ q : ↥P,W (F a q) ∂(Measure.pi fun _ : I=>clockMeasure)) = _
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
      have hVal (q : ↥P) : C (F x) q.1=F x q :=
        Subtype.val_injective.extend_apply _ _ _
      have hWin (q : ↥P) : 0<F x q ∧ F x q≤s := by
        rw [←hVal]
        rcases (mem_filter.mp q.2).2 with h|h
        · obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp h
          exact ⟨degree_gate_strict_spine_clock_pos _ _ _ _ hx.1 h,
            hi ▸ (degree_gate_spine_priority_antitone _ _ _ hx.1).2 i⟩
        · obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp h
          exact ⟨degree_gate_strict_spine_clock_pos _ _ _ _ hx.2 h,
            hi ▸ (degree_gate_spine_priority_antitone _ _ _ hx.2).2 i⟩
      have hE' := (hE (F x) s hWin hX').mp ⟨hx.1,hx.2⟩
      have he : F x∘E=x := by
        funext i
        exact hApply x i
      rwa [he] at hE'
    · exact hX
  have hSupport : ∀ᵐ x ∂(Measure.pi fun _ : I=>clockMeasure),∀ i,x i∈Ioc (0:ℝ) 1 := by
    let S : Set (I→ℝ) := Set.univ.pi (fun _ : I=>Ioc (0:ℝ) 1)
    have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _=>measurableSet_Ioc)
    let μ := Measure.pi (fun _ : I=>clockMeasure)
    have hOne : μ S=1 := by
      dsimp [μ,S]
      rw [Measure.pi_pi]
      have hC1 : clockMeasure (Ioc (0:ℝ) 1)=1 := by
        unfold clockMeasure
        rw [Measure.restrict_apply measurableSet_Ioc,Set.inter_self]
        simp
      simp [hC1]
    have hAe : ∀ᵐ x ∂μ,x∈S := by
      rw [ae_iff]
      change μ Sᶜ=0
      rw [measure_compl hS (measure_ne_top _ _),hOne,measure_univ,tsub_self]
    exact hAe.mono (fun x hx i=>hx i (Set.mem_univ _))
  have hRev : ∀ᵐ x ∂(Measure.pi fun _ : I=>clockMeasure),
      x∈rankingEvent (degreeGateForkSchedules k l r)→x∈B := hSupport.mono (by
    intro x hx hSch
    obtain ⟨E',hCh⟩ := Set.mem_iUnion.mp hSch
    have hMono : StrictMono (x∘E'.1) := hCh
    have hS := (Finset.mem_filter.mp E'.2).2
    have hLt (u v : I) (huv : E'.1.symm u<E'.1.symm v) : x u<x v := by
      simpa [Function.comp_apply] using hMono huv
    have hOrd : DegreeGateForkOrdered x :=
      ⟨fun _ _ h=>hLt _ _ (hS.1 h),fun _ _ h=>hLt _ _ (hS.2.1 h),
        fun _ _ h=>hLt _ _ (hS.2.2.1 h),fun i j=>hLt _ _ (hS.2.2.2 i j)⟩
    have hX : Function.Injective x := by
      intro u v hEq
      apply E'.1.symm.injective
      apply hMono.injective
      simpa [Function.comp_apply] using hEq
    have hFX : Function.Injective (F x) := by
      intro u v hEq
      obtain ⟨i,rfl⟩ := E.surjective u
      obtain ⟨j,rfl⟩ := E.surjective v
      rw [hApply,hApply] at hEq
      exact congrArg E (hX hEq)
    have hWin (q : ↥P) : 0<F x q ∧ F x q≤s := by
      obtain ⟨i,rfl⟩ := E.surjective q
      rw [hApply]
      exact hx i
    apply (hE (F x) s hWin hFX).mpr
    have hComp : F x∘E=x := funext (hApply x)
    rwa [hComp])
  have hInt := degree_gate_model_clock_integral h hh
  have hp : 0<degreeGatePriorityPrimitive h 1 := by
    unfold degreeGatePriorityPrimitive
    apply div_pos _ (by positivity)
    apply Real.log_pos
    nlinarith
  have hOrder := off_fresh_weighted_schedules_exact clockMeasure
    (degree_gate_fork_slots_card k l r) W hW
    (by rw [hInt]; exact (ENNReal.ofReal_pos.mpr hp).ne')
    (by rw [hInt]; exact ENNReal.ofReal_ne_top) B hB _ hDom hRev
  rw [hOrder,off_fresh_fork_schedule_exact_card]
  rw [hInt,degree_gate_shared_trunk_fork_mass h hh l r k 1 (by norm_num),
    degree_gate_chain_mass_closed h hh _ 1 (by norm_num)]
  have hβ : 0≤degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  conv_rhs => rw [ENNReal.ofReal_mul hβ]
  have hNum : 0≤((l+r).choose l:ℝ) := by positivity
  rw [ENNReal.ofReal_mul hNum,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow hp.le,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  simp only [ENNReal.div_eq_inv_mul]
  rw [show k+(l+r)=l+r+k by omega]
  dsimp [β]
  ac_rfl

#print axioms off_fresh_exact_fork_integral_one
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

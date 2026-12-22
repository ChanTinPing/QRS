module

public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointClock
public import TrueFourCycleEffectiveSharedSpokeBoundaryReflected
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The uncentered boundary variants keep the empty endpoint's fixed
deadline, and still have one physical arriving clock. -/
theorem effective_proxy_joint_spoke_left_empty_integrand {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨0,hL⟩
    let b := marks j
    effectiveJointMarkWeight ν 0 L t s marks =
      if b<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (L-1) b s then
        offLifetimeTail (ν (.inl 0)) (max t b) *
          offLifetimeTail (ν (.inr j)) b *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks (L-1) s i))
      else 0 := by
  dsimp only
  rw [effective_proxy_joint_meeting_kernel_explicit (Nat.zero_add L),effective_spoke_erased_product_split (Nat.zero_add L)]
  let j : Fin L := ⟨0,hL⟩
  have hj : j.rev.val=L-1 := by rw [Fin.val_rev]
  have hjs : j.rev.val+1=L := by omega
  have hR := effective_right_spoke_private_last_rim j ν marks s
  rw [hjs,hj] at hR
  have hmid : (Sum.inl j.castSucc : EffectivePathLifeKey L)=.inl 0 := rfl
  rw [hmid] at hR
  have h0 : EffectiveOrderedMarkPrefix marks 0 t := by
    constructor <;> intros <;> omega
  have ho := effective_orders_split_at_last_mark j.rev (fun i=>marks i.rev) s
  rw [hjs,hj,Fin.rev_rev] at ho
  have hB : effectiveMeetingDeadline (fun i=>marks i.rev) L s=marks j := by
    have he : (⟨L-1,by omega⟩ : Fin L).rev=j := by
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp [j]
      omega
    simp [effectiveMeetingDeadline,hL,he]
  have hA : effectiveMeetingDeadline marks 0 t=t := by simp [effectiveMeetingDeadline]
  have hZ : (⟨0,by omega⟩ : Fin (L+1))=0 := rfl
  simp only [hZ,hA,h0,true_and,effective_left_zero_spoke_erased_arm,hR,one_mul,hB,ho]
  split
  · ring
  · rfl

theorem effective_proxy_joint_spoke_right_empty_integrand {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨L-1,by omega⟩
    let a := marks j
    effectiveJointMarkWeight ν L 0 t s marks =
      if a<t ∧ EffectiveOrderedMarkWindow marks (L-1) a t then
        offLifetimeTail (ν (.inl (Fin.last L))) (max a s) *
          offLifetimeTail (ν (.inr j)) a *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks (L-1) t i))
      else 0 := by
  dsimp only
  rw [effective_proxy_joint_meeting_kernel_explicit (Nat.add_zero L),effective_spoke_erased_product_split (Nat.add_zero L)]
  let j : Fin L := ⟨L-1,by omega⟩
  have hjs : j.val+1=L := by dsimp [j]; omega
  have hMid : (Sum.inl j.succ : EffectivePathLifeKey L)=.inl (Fin.last L) := by
    congr 1
    exact Fin.ext hjs
  have hR := effective_left_spoke_private_last_rim j ν marks t
  rw [hjs,hMid] at hR
  have h0 : EffectiveOrderedMarkPrefix (fun i=>marks i.rev) 0 s := by
    constructor <;> intros <;> omega
  have ho := effective_orders_split_at_last_mark j marks t
  rw [hjs] at ho
  have hA : effectiveMeetingDeadline marks L t=marks j := by simp [effectiveMeetingDeadline,j,hL]
  simp only [show (⟨L,by omega⟩ : Fin (L+1))=Fin.last L from rfl,
    h0,and_true,effective_right_zero_spoke_erased_arm,hR,mul_one,hA,ho,
    show effectiveMeetingDeadline (fun i=>marks i.rev) 0 s=s by simp [effectiveMeetingDeadline]]
  split
  · ring
  · rfl

def effectiveProxyRightEmptyJointCenter {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) (t s a : ℝ) : ℝ :=
  if a<t then
    offLifetimeTail (ν (.inl (Fin.last (p+1)))) (max a s) *
      offLifetimeTail (ν (.inr (Fin.last p))) a
  else 0

theorem effective_proxy_empty_right_joint_integrand_packed {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (m : Fin (p+1)→ℝ) :
    let w := effectiveLastClockData p m
    effectiveJointMarkWeight ν (p+1) 0 t s m =
      effectiveProxyRightEmptyJointCenter ν t s w.2 * effectiveSpokeLeftArm ν t w.2 w.1 := by
  dsimp only
  rw [effective_proxy_joint_spoke_right_empty_integrand (by omega)]
  simp only [Nat.add_sub_cancel,show (⟨p,by omega⟩ : Fin (p+1))=Fin.last p from rfl]
  let w := effectiveLastClockData p m
  let a := w.2
  let x := w.1
  change _ = effectiveProxyRightEmptyJointCenter ν t s a * effectiveSpokeLeftArm ν t a x
  have ha : a=m (Fin.last p) := effective_last_clock_data_value p m
  have hx (i : Fin (p+1)) (hi : i.val<p) : effectiveCompleteMarkPrefix x i=m i := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    exact effective_last_clock_data_left p m ⟨i.val,hi⟩
  have ho := effective_window_prefix_congr _ _ hx a t
  have hd := effective_left_deadline_prefix_congr _ _ hx t
  simp only [←ha,effectiveProxyRightEmptyJointCenter,effectiveSpokeLeftArm,ho,hd]
  by_cases hT : a<t <;> by_cases hO : EffectiveOrderedMarkWindow m p a t <;>
    simp [hT,hO]

theorem effective_proxy_empty_right_joint_conditional_integral {p : ℕ}
    (μ : Fin (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    (∫ z,effectiveJointMarkWeight ν (p+1) 0 t s z ∂Measure.pi μ) =
      ∫ a,effectiveProxyRightEmptyJointCenter ν t s a *
        (∫ x,effectiveSpokeLeftArm ν t a x ∂Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i))))
        ∂μ (Fin.last p) := by
  let X := Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i)))
  let e := effectiveLastClockData p
  let f := fun a (x : Fin p→ℝ)=>effectiveSpokeLeftArm ν t a x
  let c := effectiveProxyRightEmptyJointCenter ν t s
  let K := fun w : (Fin p→ℝ)×ℝ=>c w.2*f w.2 w.1
  have hK : effectiveJointMarkWeight ν (p+1) 0 t s=K ∘ e :=
    funext (effective_proxy_empty_right_joint_integrand_packed ν t s)
  have hPres := effective_last_clock_data_preserves p μ
  have hg := effective_proxy_joint_mark_weight_integrable (p+1) 0 μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod (μ (Fin.last p))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K,integral_prod_symm _ hInt]
  simp only [K,integral_const_mul,f,c,X]

def effectiveProxyLeftEmptyJointCenter {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) (t s b : ℝ) : ℝ :=
  if b<s then
    offLifetimeTail (ν (.inl 0)) (max t b) * offLifetimeTail (ν (.inr 0)) b
  else 0

theorem effective_proxy_empty_left_joint_integrand_packed {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (m : Fin (p+1)→ℝ) :
    let w := effectiveLastClockData p (effectiveReverseClockData (p+1) m)
    effectiveJointMarkWeight ν 0 (p+1) t s m =
      effectiveProxyLeftEmptyJointCenter ν t s w.2 * effectiveSpokeRightArm ν s w.2 w.1 := by
  dsimp only
  rw [effective_proxy_joint_spoke_left_empty_integrand (by omega)]
  simp only [Nat.add_sub_cancel,show (⟨0,by omega⟩ : Fin (p+1))=0 from rfl]
  let w := effectiveLastClockData p (effectiveReverseClockData (p+1) m)
  let b := w.2
  let y := w.1
  change _ = effectiveProxyLeftEmptyJointCenter ν t s b * effectiveSpokeRightArm ν s b y
  have hb : b=m 0 := by
    change (effectiveLastClockData p (effectiveReverseClockData (p+1) m)).2 = _
    rw [effective_last_clock_data_value,effective_reverse_clock_value]
    simp
  have hy (i : Fin (p+1)) (hi : i.val<p) : effectiveCompleteMarkPrefix y i=m i.rev := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    change (effectiveLastClockData p (effectiveReverseClockData (p+1) m)).1 ⟨i.val,hi⟩=_
    rw [effective_last_clock_data_left,effective_reverse_clock_value]
    rfl
  have ho := effective_window_prefix_congr _ _ hy b s
  have hd (i : EffectivePathLifeKey (p+1)) :
      effectiveRightDeadline (fun j=>effectiveCompleteMarkPrefix y j.rev) p s i =
        effectiveRightDeadline m p s i := by
    unfold effectiveRightDeadline
    simpa only [Fin.rev_rev] using effective_left_deadline_prefix_congr _ _ hy s (effectivePathLifeRev i)
  simp only [←hb,effectiveProxyLeftEmptyJointCenter,effectiveSpokeRightArm,ho,hd]
  by_cases hT : b<s <;> by_cases hO : EffectiveOrderedMarkWindow (fun i=>m i.rev) p b s <;>
    simp [hT,hO]

theorem effective_proxy_empty_left_joint_conditional_integral {p : ℕ}
    (μ : Fin (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    (∫ z,effectiveJointMarkWeight ν 0 (p+1) t s z ∂Measure.pi μ) =
      ∫ b,effectiveProxyLeftEmptyJointCenter ν t s b *
        (∫ y,effectiveSpokeRightArm ν s b y ∂Measure.pi (fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i)).rev))
        ∂μ ((Fin.last p).rev) := by
  let μR : Fin (p+1)→Measure ℝ := fun i=>μ i.rev
  let X := Measure.pi (fun i : Fin p=>μR (effectiveLastClockIndex p (.inl i)))
  let e := (effectiveReverseClockData (p+1)).trans (effectiveLastClockData p)
  let f := fun b (y : Fin p→ℝ)=>effectiveSpokeRightArm ν s b y
  let c := effectiveProxyLeftEmptyJointCenter ν t s
  let K := fun w : (Fin p→ℝ)×ℝ=>c w.2*f w.2 w.1
  have hK : effectiveJointMarkWeight ν 0 (p+1) t s=K ∘ e :=
    funext (effective_proxy_empty_left_joint_integrand_packed ν t s)
  have hPres := (effective_last_clock_data_preserves p μR).comp (effective_reverse_clock_preserves μ)
  change MeasurePreserving e (Measure.pi μ) (X.prod (μR (Fin.last p))) at hPres
  have hg := effective_proxy_joint_mark_weight_integrable 0 (p+1) μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod (μR (Fin.last p))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K,integral_prod_symm _ hInt]
  simp only [K,integral_const_mul,f,c,X,μR]

#print axioms effective_proxy_empty_right_joint_conditional_integral
#print axioms effective_proxy_empty_left_joint_conditional_integral
end
end JSP960.TrueFourCycle

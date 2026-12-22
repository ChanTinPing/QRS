module

public import TrueFourCycleEffectiveSharedSpokeConditionalIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
set_option linter.unnecessarySeqFocus false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The positive reference joint probe prices the later central
lifetime once, but does not use a survival deficit. -/
theorem effective_proxy_joint_meeting_kernel_explicit {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (marks : Fin L→ℝ) (t s : ℝ) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let x := effectiveMeetingDeadline marks k t
    let y := effectiveMeetingDeadline (fun j=>marks j.rev) l s
    let m := offLifetimeTail (ν i)
    effectiveJointMarkWeight ν k l t s marks =
      if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s
      then m (max x y) *
        ∏ j∈univ.erase i,effectiveDeadlineTail (ν j)
          (effectiveDeadlineMerge (effectiveLeftDeadline marks k t j) (effectiveRightDeadline marks l s j))
      else 0 := by
  intro i x y m
  unfold effectiveJointMarkWeight
  by_cases hO : EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s
  · simp only [ite_eq_left hO]
    obtain ⟨hl,hr⟩ := effective_vertex_meeting_deadlines_explicit h marks t s
    change effectiveLeftDeadline marks k t i=some x at hl
    change effectiveRightDeadline marks l s i=some y at hr
    rw [←prod_erase_mul _ _ (mem_univ i),hl,hr]
    simp only [effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet,m,offLifetimeTail]
    ring
  · simp only [ite_eq_right hO]

theorem effective_proxy_joint_mark_weight_integrable {L : ℕ} (k l : ℕ)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    Integrable (effectiveJointMarkWeight ν k l t s) (Measure.pi μ) := by
  apply (integrable_const (μ:=Measure.pi μ) (1:ℝ)).mono'
    (effective_joint_mark_weight_measurable ν k l t s).aestronglyMeasurable
  filter_upwards [] with x
  have H := effective_joint_mark_weight_bounds ν k l t s x
  simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2

theorem effective_proxy_joint_spoke_interior_integrand {L k l : ℕ} (h : k+l=L)
    (hk : 0<k) (hl : 0<l) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨k-1,by omega⟩
    let j' : Fin L := ⟨k,by omega⟩
    let m := offLifetimeTail (ν (.inl ⟨k,by omega⟩))
    let x := marks j
    let y := marks j'
    effectiveJointMarkWeight ν k l t s marks =
      if x<t ∧ EffectiveOrderedMarkWindow marks (k-1) x t ∧
        y<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (l-1) y s then
        m (max x y) *
        (offLifetimeTail (ν (.inr j)) x *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks (k-1) t i))) *
        (offLifetimeTail (ν (.inr j')) y *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks (l-1) s i)))
      else 0 := by
  classical
  dsimp only
  let j : Fin L := ⟨k-1,by omega⟩
  let j' : Fin L := ⟨k,by omega⟩
  have hj : j.val+1=k := by dsimp [j]; omega
  have hj' : j'.rev.val=l-1 := by rw [Fin.val_rev]; dsimp [j']; omega
  have hjl : j'.rev.val+1=l := by omega
  have hm : (Sum.inl ⟨k,by omega⟩ : EffectivePathLifeKey L)=.inl j.succ := by
    congr 1
    exact Fin.ext hj.symm
  have hm' : (Sum.inl ⟨k,by omega⟩ : EffectivePathLifeKey L)=.inl j'.castSucc := rfl
  have hL := effective_left_spoke_private_last_rim j ν marks t
  have hR := effective_right_spoke_private_last_rim j' ν marks s
  rw [hj,←hm] at hL
  rw [hjl,hj',←hm'] at hR
  rw [effective_proxy_joint_meeting_kernel_explicit h, effective_spoke_erased_product_split h, hL,hR]
  have hLT : effectiveMeetingDeadline marks k t=marks j := by
    simp [effectiveMeetingDeadline,j, hk,show k≤L by omega]
  have hRT : effectiveMeetingDeadline (fun i=>marks i.rev) l s=marks j' := by
    have he : (⟨l-1,by omega⟩ : Fin L).rev=j' := by
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp [j']
      omega
    simp [effectiveMeetingDeadline,hl,show l≤L by omega,he]
  have ho := effective_orders_split_at_last_mark j marks t
  rw [hj] at ho
  have ho' := effective_orders_split_at_last_mark j'.rev (fun i=>marks i.rev) s
  rw [hjl,hj',Fin.rev_rev] at ho'
  rw [hLT,hRT,ho,ho']
  by_cases hh : marks j<t ∧ EffectiveOrderedMarkWindow marks (k-1) (marks j) t ∧
        marks j'<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (l-1) (marks j') s
  · have hhh := And.intro (And.intro hh.1 hh.2.1) hh.2.2
    rw [ite_eq_left hhh,ite_eq_left hh]
    ring
  · have hhh : ¬ ((marks j<t ∧ EffectiveOrderedMarkWindow marks (k-1) (marks j) t) ∧
        marks j'<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (l-1) (marks j') s) :=
      fun hn=>hh ⟨hn.1.1,hn.1.2,hn.2⟩
    rw [ite_eq_right hhh,ite_eq_right hh]

def effectiveProxyJointSpokePhysicalCenter {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s a b : ℝ) : ℝ :=
  let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
  if a<t ∧ b<s then
    m (max a b) *
      offLifetimeTail (ν (.inr ⟨p,by omega⟩)) a *
      offLifetimeTail (ν (.inr ⟨p+1,by omega⟩)) b
  else 0

theorem effective_proxy_joint_spoke_packed_integrand {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (marks : Fin L→ℝ) :
    let w := effectiveInteriorSpokeClockData h marks
    effectiveJointMarkWeight ν (p+1) (q+1) t s marks =
      effectiveProxyJointSpokePhysicalCenter h ν t s w.2.1 w.2.2.1 *
        effectiveSpokeLeftArm ν t w.2.1 w.1 *
        effectiveSpokeRightArm ν s w.2.2.1 w.2.2.2 := by
  dsimp only
  rw [effective_proxy_joint_spoke_interior_integrand h (by omega) (by omega)]
  let w := effectiveInteriorSpokeClockData h marks
  let a := w.2.1
  let b := w.2.2.1
  let x := w.1
  let y := w.2.2.2
  change _ = effectiveProxyJointSpokePhysicalCenter h ν t s a b * effectiveSpokeLeftArm ν t a x *
    effectiveSpokeRightArm ν s b y
  obtain ⟨hx,ha,hb,hy⟩ := effective_interior_spoke_clock_send_values h marks
  change a=marks ⟨p,by omega⟩ at ha
  change b=marks ⟨p+1,by omega⟩ at hb
  have hx' (i : Fin L) (hi : i.val<p) : effectiveCompleteMarkPrefix x i=marks i := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    exact hx ⟨i.val,hi⟩
  have hy' (i : Fin L) (hi : i.val<q) :
      effectiveCompleteMarkPrefix y i=marks i.rev := by
    rw [effectiveCompleteMarkPrefix,dite_eq_left hi]
    exact hy ⟨i.val,hi⟩
  have hOrdL := effective_window_prefix_congr _ _ hx' a t
  have hOrdR := effective_window_prefix_congr _ _ hy' b s
  have hDeadL := effective_left_deadline_prefix_congr _ _ hx' t
  have hDeadR (i : EffectivePathLifeKey L) :
      effectiveRightDeadline (fun j=>effectiveCompleteMarkPrefix y j.rev) q s i =
        effectiveRightDeadline marks q s i := by
    unfold effectiveRightDeadline
    simpa only [Fin.rev_rev] using effective_left_deadline_prefix_congr _ _ hy' s (effectivePathLifeRev i)
  have hidxp : (⟨p+1-1,by omega⟩ : Fin L)=⟨p,by omega⟩ := Fin.ext (by simp)
  have hcp : p+1-1=p := Nat.add_sub_cancel p 1
  have hcq : q+1-1=q := Nat.add_sub_cancel q 1
  simp only [hcp,hcq,←ha,←hb]
  unfold effectiveProxyJointSpokePhysicalCenter effectiveSpokeLeftArm effectiveSpokeRightArm
  simp only [hOrdL,hOrdR,hDeadL,hDeadR]
  by_cases ht : a<t <;> by_cases hs : b<s <;>
    by_cases hL : EffectiveOrderedMarkWindow marks p a t <;>
    by_cases hR : EffectiveOrderedMarkWindow (fun i=>marks i.rev) q b s <;>
    simp only [ht,hs,hL,hR,and_true,and_false,ite_true,ite_false,zero_mul,mul_zero]; ring

theorem effective_proxy_joint_spoke_conditional_arm_integral {L p q : ℕ} (h : p+1+(q+1)=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
    let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
    (∫ w,effectiveJointMarkWeight ν (p+1) (q+1) t s w ∂Measure.pi μ) =
      ∫ a,∫ b, effectiveProxyJointSpokePhysicalCenter h ν t s a b *
        (∫ x,effectiveSpokeLeftArm ν t a x ∂
          Measure.pi (fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i)))) *
        (∫ y,effectiveSpokeRightArm ν s b y ∂
          Measure.pi (fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i))))
        ∂μR (Fin.last q) ∂μL (Fin.last p) := by
  dsimp only
  let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
  let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
  let X := Measure.pi (fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i)))
  let Y := Measure.pi (fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i)))
  let e := effectiveInteriorSpokeClockData h
  let f := fun a (x : Fin p→ℝ)=>effectiveSpokeLeftArm ν t a x
  let g := fun b (y : Fin q→ℝ)=>effectiveSpokeRightArm ν s b y
  let c := effectiveProxyJointSpokePhysicalCenter h ν t s
  let K := fun w : EffectiveInteriorSpokeClockData p q=>c w.2.1 w.2.2.1*f w.2.1 w.1*g w.2.2.1 w.2.2.2
  have hK : effectiveJointMarkWeight ν (p+1) (q+1) t s = K ∘ e :=
    funext (effective_proxy_joint_spoke_packed_integrand h ν t s)
  have hPres := effective_interior_spoke_clock_data_preserves h μ
  have hg := effective_proxy_joint_mark_weight_integrable (p+1) (q+1) μ ν t s
  rw [hK] at hg
  have hInt : Integrable K (X.prod ((μL (Fin.last p)).prod ((μR (Fin.last q)).prod Y))) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp hg
  rw [hK]
  change (∫ w,K (e w) ∂Measure.pi μ)=_
  rw [hPres.integral_comp' K]
  exact effective_two_time_spoke_conditional_fubini X (μL (Fin.last p)) (μR (Fin.last q)) Y f g c hInt

#print axioms effective_proxy_joint_spoke_conditional_arm_integral
end
end JSP960.TrueFourCycle

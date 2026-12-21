module

public import TrueFourCycleEffectiveSharedSpokeSignedLength
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_shared_spoke_left_empty_integrand {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let h : 0+L=L := Nat.zero_add L
    let j : Fin L := ⟨0,hL⟩
    let b := marks j
    effectiveVertexMeetingMarkKernel h ν t s marks =
      if b<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (L-1) b s then
        effectivePathSpokeCov (ν (.inl 0)) t b *
          offLifetimeTail (ν (.inr j)) b *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks (L-1) s i))
      else 0 := by
  dsimp only
  rw [effective_vertex_meeting_kernel_explicit,effective_spoke_erased_product_split (Nat.zero_add L)]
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
  unfold effectivePathSpokeCov
  split
  · ring
  · rfl

theorem effective_shared_spoke_right_empty_integrand {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (marks : Fin L→ℝ) (t s : ℝ) :
    let h : L+0=L := Nat.add_zero L
    let j : Fin L := ⟨L-1,by omega⟩
    let a := marks j
    effectiveVertexMeetingMarkKernel h ν t s marks =
      if a<t ∧ EffectiveOrderedMarkWindow marks (L-1) a t then
        effectivePathSpokeCov (ν (.inl (Fin.last L))) a s *
          offLifetimeTail (ν (.inr j)) a *
          (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks (L-1) t i))
      else 0 := by
  dsimp only
  rw [effective_vertex_meeting_kernel_explicit,effective_spoke_erased_product_split (Nat.add_zero L)]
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
  unfold effectivePathSpokeCov
  split
  · ring
  · rfl

#print axioms effective_shared_spoke_left_empty_integrand
#print axioms effective_shared_spoke_right_empty_integrand
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveSharedSpokeInteriorClock
public import TrueFourCycleEffectiveArmMassChart
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
set_option linter.unnecessarySeqFocus false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveSpokeLeftArm {L p : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (t a : ℝ) (x : Fin p→ℝ) : ℝ :=
  if EffectiveOrderedMarkWindow (effectiveCompleteMarkPrefix x : Fin L→ℝ) p a t then
    ∏ i, effectiveDeadlineTail (ν i)
      (effectiveLeftDeadline (effectiveCompleteMarkPrefix x) p t i)
  else 0

def effectiveSpokeRightArm {L q : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (s b : ℝ) (y : Fin q→ℝ) : ℝ :=
  if EffectiveOrderedMarkWindow (effectiveCompleteMarkPrefix y : Fin L→ℝ) q b s then
    ∏ i, effectiveDeadlineTail (ν i)
      (effectiveRightDeadline (fun j=>effectiveCompleteMarkPrefix y j.rev) q s i)
  else 0

def effectiveSpokeCenter {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s a b : ℝ) : ℝ :=
  let m := offLifetimeTail (ν (.inl ⟨p+1,by omega⟩))
  if a<t ∧ b<s then
    m (max a b)*(1-m (min a b)) *
      offLifetimeTail (ν (.inr ⟨p,by omega⟩)) a *
      offLifetimeTail (ν (.inr ⟨p+1,by omega⟩)) b
  else 0

theorem effective_interior_spoke_packed_integrand {L p q : ℕ} (h : p+1+(q+1)=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (t s : ℝ) (marks : Fin L→ℝ) :
    let w := effectiveInteriorSpokeClockData h marks
    effectiveVertexMeetingMarkKernel h ν t s marks =
      effectiveSpokeCenter h ν t s w.2.1 w.2.2.1 *
        effectiveSpokeLeftArm ν t w.2.1 w.1 *
        effectiveSpokeRightArm ν s w.2.2.1 w.2.2.2 := by
  dsimp only
  rw [effective_shared_spoke_interior_integrand h (by omega) (by omega)]
  let w := effectiveInteriorSpokeClockData h marks
  let a := w.2.1
  let b := w.2.2.1
  let x := w.1
  let y := w.2.2.2
  change _ = effectiveSpokeCenter h ν t s a b * effectiveSpokeLeftArm ν t a x *
    effectiveSpokeRightArm ν s b y
  obtain ⟨hx,ha,hb,hy⟩ := effective_interior_spoke_clock_send_values h marks
  change a=marks ⟨p,by omega⟩ at ha
  change b=marks ⟨p+1,by omega⟩ at hb
  have hx' (i : Fin L) (hi : i.val<p) : effectiveCompleteMarkPrefix x i=marks i := by
    rw [effectiveCompleteMarkPrefix,dif_pos hi]
    exact hx ⟨i.val,hi⟩
  have hy' (i : Fin L) (hi : i.val<q) :
      effectiveCompleteMarkPrefix y i=marks i.rev := by
    rw [effectiveCompleteMarkPrefix,dif_pos hi]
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
  simp only [hcp,hcq,hidxp,←ha,←hb]
  unfold effectiveSpokeCenter effectiveSpokeLeftArm effectiveSpokeRightArm
  simp only [hOrdL,hOrdR,hDeadL,hDeadR]
  by_cases ht : a<t <;> by_cases hs : b<s <;>
    by_cases hL : EffectiveOrderedMarkWindow marks p a t <;>
    by_cases hR : EffectiveOrderedMarkWindow (fun i=>marks i.rev) q b s <;>
    simp only [ht,hs,hL,hR,and_true,and_false,false_and,true_and,if_true,if_false,zero_mul,mul_zero] <;> ring

#print axioms effective_interior_spoke_packed_integrand
end
end JSP960.TrueFourCycle

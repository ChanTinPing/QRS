module

public import TrueFourCycleEffectiveSharedSpokeTerminalRim
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_shared_spoke_interior_integrand {L k l : ℕ} (h : k+l=L)
    (hk : 0<k) (hl : 0<l) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (marks : Fin L→ℝ) (t s : ℝ) :
    let j : Fin L := ⟨k-1,by omega⟩
    let j' : Fin L := ⟨k,by omega⟩
    let m := offLifetimeTail (ν (.inl ⟨k,by omega⟩))
    let x := marks j
    let y := marks j'
    effectiveVertexMeetingMarkKernel h ν t s marks =
      if x<t ∧ EffectiveOrderedMarkWindow marks (k-1) x t ∧
        y<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) (l-1) y s then
        m (max x y)*(1-m (min x y)) *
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
  rw [effective_vertex_meeting_kernel_explicit, effective_spoke_erased_product_split h, hL,hR]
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

#print axioms effective_shared_spoke_interior_integrand
end
end JSP960.TrueFourCycle

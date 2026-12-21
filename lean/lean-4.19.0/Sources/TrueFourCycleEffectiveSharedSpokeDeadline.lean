module

public import TrueFourCycleEffectiveIntegratedVertexAuto
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveMeetingDeadline {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if hk : 0<k ∧ k≤L then marks ⟨k-1,by omega⟩ else t

theorem effective_vertex_meeting_deadlines_explicit {L k l : ℕ} (h : k+l=L)
    (marks : Fin L→ℝ) (t s : ℝ) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    effectiveLeftDeadline marks k t i=some (effectiveMeetingDeadline marks k t) ∧
    effectiveRightDeadline marks l s i=some (effectiveMeetingDeadline (fun j=>marks j.rev) l s) := by
  have one (m : Fin L→ℝ) (j : ℕ) (hj : j≤L) (u : ℝ) :
      effectiveLeftDeadline m j u (.inl ⟨j,by omega⟩)=some (effectiveMeetingDeadline m j u) := by
    by_cases h0 : j=0
    · subst j
      simp [effectiveLeftDeadline,effectiveMeetingDeadline]
    · have hp : 0<j ∧ j≤L := ⟨by omega,hj⟩
      simp [effectiveLeftDeadline,effectiveMeetingDeadline,h0,hp]
  dsimp only
  refine ⟨one marks k (by omega) t,?_⟩
  change effectiveLeftDeadline (fun j=>marks j.rev) l s (.inl (Fin.rev ⟨k,by omega⟩)) = _
  have hr : Fin.rev (⟨k,by omega⟩ : Fin (L+1))=⟨l,by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_rev]
    simp only
    omega
  rw [hr]
  exact one _ l (by omega) s

/-- Zero-safe form: the shared spoke is priced once at the later time,
times the earlier survival deficit.  No dividing by a survival probability. -/
theorem effective_vertex_tail_covariance_factor (m : ℝ→ℝ) (x y : ℝ) :
    m (max x y)-m x*m y = m (max x y)*(1-m (min x y)) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]; ring
  · rw [max_eq_left h,min_eq_right h]; ring

theorem effective_vertex_meeting_kernel_explicit {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) (marks : Fin L→ℝ) (t s : ℝ) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let x := effectiveMeetingDeadline marks k t
    let y := effectiveMeetingDeadline (fun j=>marks j.rev) l s
    let m := offLifetimeTail (ν i)
    effectiveVertexMeetingMarkKernel h ν t s marks =
      if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s
      then m (max x y)*(1-m (min x y)) *
        ∏ j∈univ.erase i,effectiveDeadlineTail (ν j)
          (effectiveDeadlineMerge (effectiveLeftDeadline marks k t j) (effectiveRightDeadline marks l s j))
      else 0 := by
  dsimp only
  unfold effectiveVertexMeetingMarkKernel
  split
  · obtain ⟨hl,hr⟩ := effective_vertex_meeting_deadlines_explicit h marks t s
    dsimp only
    rw [hl,hr]
    simp only [effectiveDeadlineMerge, effectiveDeadlineTail]
    congr 1
    exact effective_vertex_tail_covariance_factor (offLifetimeTail (ν (.inl ⟨k,by omega⟩))) _ _
  · rfl

#print axioms effective_vertex_meeting_kernel_explicit
end
end JSP960.TrueFourCycle

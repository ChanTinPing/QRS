module

public import TrueFourCycleEffectiveRelativePortProductCentre
public import TrueFourCycleEffectiveSharedSpokeDeadline
public import TrueFourCycleEffectiveMarkIntegrable
public import TrueFourCycleEffectiveFactorPathWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_deadline_tail_relative (a b : Measure ℝ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] {δ : ℝ} (hδ : 0≤δ)
    (h : ∀ t∈Icc (0:ℝ) 1,|offLifetimeTail a t-offLifetimeTail b t|≤δ*offLifetimeTail b t)
    (d : Option ℝ) (hd : ∀ t,d=some t→t∈Icc (0:ℝ) 1) :
    |effectiveDeadlineTail a d-effectiveDeadlineTail b d|≤δ*effectiveDeadlineTail b d := by
  cases d with
  | none => simpa [effectiveDeadlineTail,effectiveDeadlineSet] using hδ
  | some t => exact h t (hd t rfl)

theorem effective_proxy_left_deadline_in_unit {L : ℕ} (marks : Fin L→ℝ)
    (k : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hm : ∀ i,marks i∈Icc (0:ℝ) 1)
    (i : EffectivePathLifeKey L) {x : ℝ}
    (hx : effectiveLeftDeadline marks k t i=some x) : x∈Icc (0:ℝ) 1 := by
  cases i with
  | inl i =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · injection hx with he
      exact he ▸ ht
    · split at hx
      · injection hx with he
        exact he ▸ hm _
      · cases hx
  | inr j =>
    simp only [effectiveLeftDeadline] at hx
    split at hx
    · injection hx with he
      exact he ▸ hm j
    · cases hx

theorem effective_proxy_deadline_merge_in_unit (a b : Option ℝ)
    (ha : ∀ t,a=some t→t∈Icc (0:ℝ) 1)
    (hb : ∀ t,b=some t→t∈Icc (0:ℝ) 1)
    {x : ℝ} (hx : effectiveDeadlineMerge a b=some x) :
    x∈Icc (0:ℝ) 1 := by
  cases a with
  | none => exact hb x (by simpa only [effectiveDeadlineMerge] using hx)
  | some a =>
    cases b with
    | none => exact ha x (by simpa only [effectiveDeadlineMerge] using hx)
    | some b =>
      have h : max a b=x := by simpa only [effectiveDeadlineMerge,Option.some.injEq] using hx
      have hA := ha a rfl
      have hB := hb b rfl
      exact h ▸ ⟨hA.1.trans (le_max_left a b),max_le hA.2 hB.2⟩

theorem effective_proxy_meeting_deadline_unit {L : ℕ} (marks : Fin L→ℝ) (k : ℕ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hm : ∀ i,marks i∈Icc (0:ℝ) 1) :
    effectiveMeetingDeadline marks k t∈Icc (0:ℝ) 1 := by
  unfold effectiveMeetingDeadline
  split
  · exact hm _
  · exact ht

/-- Pointwise exact shared-spoke rebase. The positive majorant uses
the later central survival *without* its deficit multiplier, so
the comparison is valid even when the deficit is zero. It applies
also to the empty-arm boundary cuts. -/
theorem effective_proxy_vertex_kernel_rebase {L k l : ℕ} (h : k+l=L)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (a i)] [∀ i,IsProbabilityMeasure (b i)]
    (marks : Fin L→ℝ) (hm : ∀ i,marks i∈Icc (0:ℝ) 1)
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1→
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z) :
    let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
    let d := effectiveMeetingDeadline marks k t
    let e := effectiveMeetingDeadline (fun j=>marks j.rev) l s
    let S := univ.erase i
    let left := effectiveLeftDeadline marks k t
    let right := effectiveRightDeadline marks l s
    (1+δ)^S.card≤2 →
    |effectiveVertexMeetingMarkKernel h a t s marks-
      effectiveVertexMeetingMarkKernel h b t s marks|≤
    if EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s then
      (2*(S.card:ℝ)*δ*(1+δ)+2*δ)*offLifetimeTail (b i) (max d e)*
        ∏ j∈S,effectiveDeadlineTail (b j) (effectiveDeadlineMerge (left j) (right j))
    else 0 := by
  intro i d e S left right hPow
  have hd := effective_proxy_meeting_deadline_unit marks k ht hm
  have he := effective_proxy_meeting_deadline_unit (fun j=>marks j.rev) l hs (fun j=>hm j.rev)
  have hMax : max d e∈Icc (0:ℝ) 1 := ⟨hd.1.trans (le_max_left _ _),max_le hd.2 he.2⟩
  have hMin : min d e∈Icc (0:ℝ) 1 := ⟨le_min hd.1 he.1,(min_le_left _ _).trans hd.2⟩
  let M j := effectiveDeadlineMerge (left j) (right j)
  have hM (j) (z : ℝ) (hz : M j=some z) : z∈Icc (0:ℝ) 1 := by
    exact effective_proxy_deadline_merge_in_unit (left j) (right j)
      (fun _ hX=>effective_proxy_left_deadline_in_unit marks k ht hm j hX)
      (fun _ hX=>effective_proxy_left_deadline_in_unit (fun j=>marks j.rev) l hs
        (fun j=>hm j.rev) (effectivePathLifeRev j) hX) hz
  rw [effective_vertex_meeting_kernel_explicit h a,effective_vertex_meeting_kernel_explicit h b]
  by_cases ho : EffectiveOrderedMarkPrefix marks k t ∧ EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s
  · simp only [ite_eq_left ho]
    have H := effective_port_trim_shared_center_word S
      (fun j=>effectiveDeadlineTail (a j) (M j))
      (fun j=>effectiveDeadlineTail (b j) (M j))
      hδ hPow
      (fun j _=>(effective_deadline_tail_bounds (a j) (M j)).1)
      (fun j _=>(effective_deadline_tail_bounds (b j) (M j)).1)
      (fun j _=>effective_proxy_deadline_tail_relative (a j) (b j) hδ (hRel j) (M j) (hM j))
      (effective_lifetime_tail_bounds (b i) (max d e)).1
      (effective_lifetime_tail_bounds (a i) (max d e)).1
      (effective_lifetime_tail_bounds (a i) (min d e)).1
      (effective_lifetime_tail_bounds (a i) (min d e)).2
      (effective_lifetime_tail_bounds (b i) (min d e)).2
      (hRel i _ hMax) (hRel i _ hMin)
    simpa only [M,mul_comm] using H
  · simp [ho]

#print axioms effective_proxy_vertex_kernel_rebase
end
end JSP960.TrueFourCycle

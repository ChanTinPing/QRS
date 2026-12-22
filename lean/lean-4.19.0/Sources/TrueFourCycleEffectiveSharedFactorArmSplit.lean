module

public import TrueFourCycleEffectiveProbeDisjoint
public import TrueFourCycleEffectiveProbeSectorLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_left_deadline_remove_last {L : ℕ} (j : Fin L)
    (marks : Fin L→ℝ) (t : ℝ) (i : EffectivePathLifeKey L)
    (hs : i≠.inl j.succ) (hr : i≠.inr j) :
    effectiveLeftDeadline marks (j.val+1) t i = effectiveLeftDeadline marks j.val t i := by
  cases i with
  | inl i =>
    have hh : i.val≠j.val+1 := by
      intro h
      exact hs (congrArg Sum.inl (Fin.ext h))
    have hLe : (i.val≤j.val+1) ↔ i.val≤j.val := by omega
    simp [effectiveLeftDeadline,hLe]
  | inr i =>
    have hh : i.val≠j.val := by
      intro h
      exact hr (congrArg Sum.inr (Fin.ext h))
    have hLt : (i.val<j.val+1) ↔ i.val<j.val := by omega
    simp [effectiveLeftDeadline,hLt]

theorem effective_right_deadline_remove_last {L : ℕ} (j : Fin L)
    (marks : Fin L→ℝ) (s : ℝ) (i : EffectivePathLifeKey L)
    (hs : i≠.inl j.castSucc) (hr : i≠.inr j) :
    effectiveRightDeadline marks (j.rev.val+1) s i =
    effectiveRightDeadline marks j.rev.val s i := by
  unfold effectiveRightDeadline
  apply effective_left_deadline_remove_last j.rev
  · intro h
    apply hs
    have hh : effectivePathLifeRev (Sum.inl j.castSucc : EffectivePathLifeKey L)=
        Sum.inl j.rev.succ := by
      change Sum.inl j.castSucc.rev = Sum.inl j.rev.succ
      congr 1
      apply Fin.ext
      simp [Fin.val_rev]
      omega
    rw [←hh] at h
    have he := congrArg effectivePathLifeRev h
    simpa only [effective_path_life_rev_rev] using he
  · intro h
    apply hr
    change effectivePathLifeRev i = effectivePathLifeRev (Sum.inr j) at h
    have he := congrArg effectivePathLifeRev h
    simpa only [effective_path_life_rev_rev] using he

/-- Both adjacent-spoke marks at the common face are redundant, as
already proved by the winner deadlines. After this deletion the
remaining deadlines are literally two nonintersecting arms, not a new
conditional independence approximation. -/
theorem effective_shared_mark_rest_is_two_arms {L : ℕ} (j : Fin L)
    (marks : Fin L→ℝ) (t s : ℝ) (i : EffectivePathLifeKey L) (hi : i≠.inr j) :
    effectiveSharedFactorRest j (effectiveLeftDeadline marks (j.val+1) t)
      (effectiveRightDeadline marks (j.rev.val+1) s) i =
      effectiveDeadlineMerge
        (effectiveLeftDeadline marks j.val t i)
        (effectiveRightDeadline marks j.rev.val s i) := by
  have hN : j.succ≠j.castSucc := by
    intro h
    have hh := congrArg Fin.val h
    change j.val+1=j.val at hh
    omega
  by_cases hL : i=Sum.inl j.castSucc
  · subst i
    rw [effectiveSharedFactorRest,ite_eq_left rfl, effective_left_deadline_remove_last j _
      _ _ (fun h=>hN (Sum.inl.inj h).symm) hi]
    have hR : effectiveRightDeadline marks j.rev.val s
        (Sum.inl j.castSucc)=none := by
      rw [effective_right_spoke_none]
      simp [Fin.val_rev]
      omega
    rw [hR,effective_deadline_merge_right_none]
  · by_cases hR : i=Sum.inl j.succ
    · subst i
      rw [effectiveSharedFactorRest,ite_eq_right hL,ite_eq_left rfl,
        effective_right_deadline_remove_last j _ _ _ hL hi]
      have hL' : effectiveLeftDeadline marks j.val t (Sum.inl j.succ)=none := by
        rw [effective_left_spoke_none]
        simp
      rw [hL']
      cases effectiveRightDeadline marks j.rev.val s (Sum.inl j.succ) <;> rfl
    · rw [effectiveSharedFactorRest, ite_eq_right hL,ite_eq_right hR,
        effective_left_deadline_remove_last j _ _ _ hR hi,
        effective_right_deadline_remove_last j _ _ _ hL hi]

theorem effective_shared_mark_lifetime_product {L : ℕ} (j : Fin L)
    (marks : Fin L→ℝ) (t s : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (∏ i∈univ.erase (Sum.inr j), effectiveDeadlineTail (ν i)
      (effectiveSharedFactorRest j (effectiveLeftDeadline marks (j.val+1) t)
      (effectiveRightDeadline marks (j.rev.val+1) s) i)) =
      (∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks j.val t i)) *
      (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks j.rev.val s i)) := by
  classical
  let M := fun i => effectiveDeadlineTail (ν i) (effectiveDeadlineMerge
      (effectiveLeftDeadline marks j.val t i) (effectiveRightDeadline marks j.rev.val s i))
  have hMid : M (.inr j)=1 := by
    have hl : effectiveLeftDeadline marks j.val t (.inr j)=none := by
      simp [effectiveLeftDeadline]
    have hr : effectiveRightDeadline marks j.rev.val s (.inr j)=none := by
      simp [effectiveLeftDeadline,effectiveRightDeadline,effectivePathLifeRev]
    dsimp only [M]
    rw [hl,hr]
    simp [effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet]
  have hJ : j.val+j.rev.val<L := by rw [Fin.val_rev]; omega
  calc
    _ = ∏ i∈univ.erase (.inr j), M i := by
      apply prod_congr rfl
      intro i hi
      rw [effective_shared_mark_rest_is_two_arms j marks t s i (mem_erase.mp hi).1]
    _ = ∏ i,M i := by
      have hh := prod_erase_mul (s:=univ) M (mem_univ (.inr j : EffectivePathLifeKey L))
      rwa [hMid,mul_one] at hh
    _ = _ := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl (fun i _=>effectiveDeadline_tail_disjoint
        (effective_disjoint_probe_lifetime_domains hJ marks t s i))

def EffectiveOrderedMarkWindow {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (a b : ℝ) : Prop :=
  EffectiveOrderedMarkPrefix marks k b ∧
    ∀ i : Fin L,i.val<k→a < marks i

theorem effective_orders_split_at_last_mark {L : ℕ} (j : Fin L) (marks : Fin L→ℝ) (t : ℝ) :
    EffectiveOrderedMarkPrefix marks (j.val+1) t ↔
      marks j<t ∧ EffectiveOrderedMarkWindow marks j.val (marks j) t := by
  constructor
  · intro H
    refine ⟨H.1 j (by omega), ⟨fun i hi=>H.1 i (by omega), ?_⟩,?_⟩
    · intro i k hik hk
      exact H.2 i k hik (by omega)
    · intro i hi
      exact H.2 i j hi (by omega)
  · rintro ⟨hJ,hP,hEarly⟩
    constructor
    · intro i hi
      by_cases h : i.val<j.val
      · exact hP.1 i h
      · have he : i=j := Fin.ext (by omega)
        simpa [he] using hJ
    · intro i k hik hk
      by_cases h : k.val<j.val
      · exact hP.2 i k hik h
      · have he : k=j := Fin.ext (by omega)
        subst k
        exact hEarly i hik

/-- The shared gate has its own physical time. The remaining two
ordered arms run independently above that time, with the stated
different outer horizons. This is an equality for the joint term. -/
theorem effective_shared_mark_two_ordered_arm_integrand {L : ℕ}
    (j : Fin L) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (((Measure.pi μ).prod (Measure.pi ν))
      (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal =
    ∫ marks, if marks j<t ∧ marks j<s ∧
        EffectiveOrderedMarkWindow marks j.val (marks j) t ∧
        EffectiveOrderedMarkWindow (fun i=>marks i.rev) j.rev.val (marks j) s then
      offLifetimeTail (ν (.inr j)) (marks j) *
        ((∏ i,effectiveDeadlineTail (ν i) (effectiveLeftDeadline marks j.val t i)) *
        (∏ i,effectiveDeadlineTail (ν i) (effectiveRightDeadline marks j.rev.val s i)))
      else 0 ∂Measure.pi μ := by
  classical
  have hk : j.val+1≤L := by omega
  have hl : j.rev.val+1≤L := by have h:=j.rev.isLt; omega
  have he : (j.val+1)+(j.rev.val+1)=L+1 := by rw [Fin.val_rev]; omega
  rw [effective_probe_shared_one_factor_probability hk hl he t s μ ν]
  have hj : (⟨j.val+1-1,by omega⟩ : Fin L)=j := Fin.ext (by change j.val+1-1=j.val; omega)
  simp_rw [hj,effective_shared_mark_lifetime_product j]
  apply integral_congr_ae
  filter_upwards [] with marks
  have hLeft := effective_orders_split_at_last_mark j marks t
  have hRight := effective_orders_split_at_last_mark j.rev (fun i=>marks i.rev) s
  simp only [Fin.rev_rev] at hRight
  simp only [hLeft,hRight]
  have hCond :
      (marks j<t ∧ EffectiveOrderedMarkWindow marks j.val (marks j) t) ∧
      (marks j<s ∧ EffectiveOrderedMarkWindow (fun i=>marks i.rev) j.rev.val (marks j) s) ↔
      marks j<t ∧ marks j<s ∧ EffectiveOrderedMarkWindow marks j.val (marks j) t ∧
        EffectiveOrderedMarkWindow (fun i=>marks i.rev) j.rev.val (marks j) s := by tauto
  simp only [hCond]

#print axioms effective_shared_mark_two_ordered_arm_integrand
#print axioms effective_shared_mark_lifetime_product
#print axioms effective_shared_mark_rest_is_two_arms
end
end JSP960.TrueFourCycle

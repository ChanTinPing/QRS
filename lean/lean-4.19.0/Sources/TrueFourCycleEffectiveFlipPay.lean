module

public import TrueFourCycleEffectivePathSupport
public import TrueFourCycleNativeGuardedScopedEffective
@[expose] public section

/-! A marked effective difference pays for all preceding common
gates. This remains true past the physical diagnostic: the two
alive singleton requirements are deterministic consequences of the
full effective recursion, not a conditional approximation on the
real trajectory. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section

def PaidEffectiveWord : ℝ→List EffectivePathStep→Prop
  | _,[] => True
  | t,s::ls => s.eligible t=true ∧ PaidEffectiveWord s.mark ls

theorem effective_common_path_flip_pays_prefix
    (pref l r : List EffectivePathStep) (t : ℝ)
    (h : normalizedEffectivePath (pref++l) t≠normalizedEffectivePath (pref++r) t) :
    PaidEffectiveWord t pref := by
  induction pref generalizing t with
  | nil => trivial
  | cons a as ih =>
    cases he : a.eligible t
    · exact (h (by simp [normalizedEffectivePath,he])).elim
    · refine ⟨he,ih a.mark ?_⟩
      intro hEq
      apply h
      simp only [List.cons_append,normalizedEffectivePath,hEq]

theorem effective_endpoint_flip_pays_when_initial_lifetime_common
    (D : ℝ) (pref l r : List EffectivePathStep) (t : ℝ)
    (h : effectivePathEndpoint D (pref++l) t≠effectivePathEndpoint D (pref++r) t) :
    t<D ∧ PaidEffectiveWord t pref := by
  by_cases ht : t<D
  · exact ⟨ht,effective_common_path_flip_pays_prefix pref l r t (fun hEq=>h (by simp [effectivePathEndpoint,hEq]))⟩
  · exact (h (by simp [effectivePathEndpoint,ht])).elim

theorem paid_effective_word_marks_strictly_decrease_and_pass_both
    {t : ℝ} {xs : List EffectivePathStep} (h : PaidEffectiveWord t xs) :
    (∀ s∈xs,s.mark<t ∧ s.mark<s.nextDeath ∧ s.mark<s.sideDeath) ∧
      xs.Pairwise (fun a b=>b.mark<a.mark) := by
  induction xs generalizing t with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hA,hAs⟩ := h
    have ht : a.mark<t ∧ a.mark<a.nextDeath ∧ a.mark<a.sideDeath := of_decide_eq_true hA
    have hTail := ih hAs
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun u hu=>(hTail.1 u hu).1,hTail.2⟩⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hU
    · exact ht
    · obtain ⟨h₁,h₂,h₃⟩ := hTail.1 u hU
      exact ⟨h₁.trans ht.1,h₂,h₃⟩

theorem paid_effective_word_probe_one
    {t : ℝ} {xs : List EffectivePathStep} (h : PaidEffectiveWord t xs) :
    effectivePathProbe xs.length xs t=1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨hA,hAs⟩ := h
    simp only [List.length_cons,effectivePathProbe,hA,pathBoolWeight,ite_true,ih hAs,mul_one]

theorem effective_two_active_path_flips_pay_both_prefixes
    (D₁ D₂ : ℝ) (pre₁ l₁ r₁ pre₂ l₂ r₂ : List EffectivePathStep) (s t : ℝ)
    (h₁ : effectivePathEndpoint D₁ (pre₁++l₁) s≠effectivePathEndpoint D₁ (pre₁++r₁) s)
    (h₂ : effectivePathEndpoint D₂ (pre₂++l₂) t≠effectivePathEndpoint D₂ (pre₂++r₂) t) :
    (s<D₁ ∧ t<D₂) ∧
    (∀ g∈pre₁,g.mark<g.nextDeath ∧ g.mark<g.sideDeath) ∧
    (∀ g∈pre₂,g.mark<g.nextDeath ∧ g.mark<g.sideDeath) ∧
    pre₁.Pairwise (fun a b=>b.mark<a.mark) ∧ pre₂.Pairwise (fun a b=>b.mark<a.mark) := by
  obtain ⟨hs,hP⟩ := effective_endpoint_flip_pays_when_initial_lifetime_common D₁ pre₁ l₁ r₁ s h₁
  obtain ⟨ht,hQ⟩ := effective_endpoint_flip_pays_when_initial_lifetime_common D₂ pre₂ l₂ r₂ t h₂
  have hX := paid_effective_word_marks_strictly_decrease_and_pass_both hP
  have hY := paid_effective_word_marks_strictly_decrease_and_pass_both hQ
  exact ⟨⟨hs,ht⟩,fun z hz=>(hX.1 z hz).2,fun z hz=>(hY.1 z hz).2,hX.2,hY.2⟩

end
end JSP960.TrueFourCycle


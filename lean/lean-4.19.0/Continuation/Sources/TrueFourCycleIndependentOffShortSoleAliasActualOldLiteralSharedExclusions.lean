module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldLiteralShortExclusions
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_old_exact_one {α : Type*} (L : List α) (h : L.length=1) :
    ∃ a,L=[a] := by
  cases L with
  | nil => simp at h
  | cons a R =>
    simp only [List.length_cons] at h
    have hR : R=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,by rw [hR]⟩

private theorem off_old_exact_two {α : Type*} (L : List α) (h : L.length=2) :
    ∃ a b,L=[a,b] := by
  cases L with
  | nil => simp at h
  | cons a R =>
    obtain ⟨b,rfl⟩ := off_old_exact_one R (by simp at h; omega)
    exact ⟨a,b,rfl⟩

private theorem off_short_old_shared_one_or_two_return
    (T : Finset Offer) (e j : Edge) (σ : Offer) (x s : ℕ)
    (L : List ℕ) (A : DegreeGateWord)
    (hL : OffShortAliasRimTrace x s L A) (hY : (s::L).getLast?=some s)
    (hA : degreeGateAllowedWord T e none ((σ,j)::A))
    (hPos : 0<L.length) (hShort : L.length≤2) : False := by
  have hLen := off_short_alias_rim_trace_length x s L A hL
  rcases (show L.length=1 ∨ L.length=2 by omega) with h|h
  · obtain ⟨v,rfl⟩ := off_old_exact_one L h
    obtain ⟨⟨τ,g⟩,rfl⟩ := off_old_exact_one A (by omega)
    have hV : v=s := by simpa using hY
    exact hL.2.2.1 hV.symm
  · obtain ⟨v,w,rfl⟩ := off_old_exact_two L h
    obtain ⟨⟨τ,g⟩,⟨υ,f⟩,rfl⟩ := off_old_exact_two A (by omega)
    have hV : w=s := by simpa using hY
    subst w
    have hOmit : υ≠τ := by
      intro he
      exact hA.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg some he)
    exact off_short_alias_same_exit_two_return_impossible x s v τ υ g f hL hOmit

/-- In the same-exit actual roster, neither a one-empty return
of length at most two nor two identical single steps is admitted. -/
theorem off_short_old_actual_shared_length
    (T : Finset Offer) (e j : Edge) (σ : Offer)
    (x s y : ℕ) (L R : List ℕ) (A B : DegreeGateWord)
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x s R B)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (s::R).getLast?=some y)
    (hA : degreeGateAllowedWord T e none ((σ,j)::A))
    (hB : degreeGateAllowedWord T e none ((σ,j)::B))
    (hNe : A≠B)
    (hCut : ¬DegreeGateSharedIndex ((σ,j)::A) ((σ,j)::B) 1) :
    3≤L.length+R.length := by
  by_contra! hShort
  have hLA := off_short_alias_rim_trace_length x s L A hL
  have hRB := off_short_alias_rim_trace_length x s R B hR
  by_cases h₀ : L=[]
  · subst L
    have hS : s=y := by simpa using hY₁
    subst y
    have hPos : 0<R.length := by
      by_contra! h
      have hA0 : A=[] := List.length_eq_zero_iff.mp (by simpa using hLA.symm)
      have hB0 : B=[] := List.length_eq_zero_iff.mp (by omega)
      exact hNe (hA0.trans hB0.symm)
    exact off_short_old_shared_one_or_two_return T e j σ x s R B hR hY₂ hB hPos (by simp at hShort; omega)
  · by_cases h₁ : R=[]
    · subst R
      have hS : s=y := by simpa using hY₂
      subst y
      have hPos : 0<L.length := by
        by_contra! h
        exact h₀ (List.length_eq_zero_iff.mp (by omega))
      exact off_short_old_shared_one_or_two_return T e j σ x s L A hL hY₁ hA hPos (by simp at hShort; omega)
    · have hLp : 0<L.length := by by_contra! h; exact h₀ (List.length_eq_zero_iff.mp (by omega))
      have hRp : 0<R.length := by by_contra! h; exact h₁ (List.length_eq_zero_iff.mp (by omega))
      obtain ⟨v,rfl⟩ := off_old_exact_one L (by omega)
      obtain ⟨w,rfl⟩ := off_old_exact_one R (by omega)
      have hv : v=y := by simpa using hY₁
      have hw : w=y := by simpa using hY₂
      subst v
      subst w
      obtain ⟨⟨τ,g⟩,rfl⟩ := off_old_exact_one A hLA.symm
      obtain ⟨⟨υ,f⟩,rfl⟩ := off_old_exact_one B hRB.symm
      exact off_short_old_equal_exit_two_single_forbidden x s y σ τ υ g f j hL hR hCut

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

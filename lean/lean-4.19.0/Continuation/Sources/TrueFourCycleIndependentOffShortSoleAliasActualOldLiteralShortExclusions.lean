module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldLiteralJoinCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_short_old_word_first_omit
    (T : Finset Offer) (e f g : Edge) (σ τ : Offer) (V : DegreeGateWord)
    (h : degreeGateAllowedWord T e none ((σ,f)::(τ,g)::V)) : τ≠σ := by
  intro he
  exact h.2.2.2.2.2.2.1 (congrArg some he)

private theorem off_short_old_word_second_omit
    (T : Finset Offer) (e f g j : Edge) (σ τ υ : Offer) (V : DegreeGateWord)
    (h : degreeGateAllowedWord T e none ((σ,f)::(τ,g)::(υ,j)::V)) : υ≠τ := by
  intro he
  exact h.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg some he)

/-- Minimal different-exit old closed rim: the zero/one-hop cases
are eliminated by literal terminal equality and actual omission. -/
theorem off_short_old_actual_distinct_length
    (T : Finset Offer) (e j₁ j₂ : Edge) (σ : Offer)
    (x s t y : ℕ) (L R : List ℕ) (A B : DegreeGateWord)
    (hne : s≠t) (hσ : faceVerts σ={x,s,t})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x t R B)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (t::R).getLast?=some y)
    (hA : degreeGateAllowedWord T e none ((σ,j₁)::A))
    (hB : degreeGateAllowedWord T e none ((σ,j₂)::B)) :
    2≤L.length+R.length := by
  by_contra! hShort
  have hLA := off_short_alias_rim_trace_length x s L A hL
  have hRB := off_short_alias_rim_trace_length x t R B hR
  cases L with
  | nil =>
    have hS : s=y := by simpa using hY₁
    cases R with
    | nil =>
      have hT : t=y := by simpa using hY₂
      exact hne (hS.trans hT.symm)
    | cons v R =>
      have hRnil : R=[] := List.length_eq_zero_iff.mp (by
        change 0 + (R.length + 1) < 2 at hShort
        omega)
      subst R
      have hV : v=y := by simpa using hY₂
      have hBlen : B.length=1 := hRB.symm
      cases B with
      | nil => simp at hBlen
      | cons τ B =>
        have hBnil : B=[] := List.length_eq_zero_iff.mp (by simpa using hBlen)
        subst B
        obtain ⟨τ,g⟩ := τ
        have hSwap : faceVerts σ={x,t,s} := by simpa [Finset.pair_comm] using hσ
        have hr : OffShortAliasRimTrace x t [s] [(τ,g)] := by simpa [hS,hV] using hR
        exact off_short_alias_distinct_exit_single_impossible x t s σ τ g hSwap hr
          (off_short_old_word_first_omit T e j₂ g σ τ [] hB)
  | cons v L =>
    have hLnil : L=[] := List.length_eq_zero_iff.mp (by simp at hShort; omega)
    have hRnil : R=[] := List.length_eq_zero_iff.mp (by simp at hShort; omega)
    subst L R
    have hV : v=y := by simpa using hY₁
    have hT : t=y := by simpa using hY₂
    have hAlen : A.length=1 := hLA.symm
    cases A with
    | nil => simp at hAlen
    | cons τ A =>
      have hAnil : A=[] := List.length_eq_zero_iff.mp (by simpa using hAlen)
      subst A
      obtain ⟨τ,g⟩ := τ
      have hl : OffShortAliasRimTrace x s [t] [(τ,g)] := by simpa [hT,hV] using hL
      exact off_short_alias_distinct_exit_single_impossible x s t σ τ g hσ hl
        (off_short_old_word_first_omit T e j₁ g σ τ [] hA)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

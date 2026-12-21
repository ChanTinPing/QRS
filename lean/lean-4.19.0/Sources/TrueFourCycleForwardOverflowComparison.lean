module

public import TrueFourCycleInducedExcessCompare
@[expose] public section

/-! Two terminal root edges that do not share a host triangle have
a weaker initial seed allowance than the planted pivot triangle.
When the born-label containment is certified, forward overflow at
40 forces backward overflow at 40 without any extra cap padding. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival

theorem forward_overflow_forces_backward_overflow
    {m n : ℕ} (forward : BirthLog m) (backward : BirthLog n)
    (hHost : forward.host=backward.host)
    (hSeedF : forward.seed.card=3) (hSeenF : forward.initial.card=3)
    (hSeedB : backward.seed.card=2) (hSeenB : 3≤backward.initial.card)
    (hStart : backward.initial⊆forward.enrolled)
    (hLabels : forward.enrolled⊆backward.enrolled)
    (J : ℕ) (h : J≤forward.extra.card) : J+1≤backward.extra.card := by
  have hb := birth_log_excess_compare forward backward hHost hStart hLabels
  omega

end JSP960.TrueFourCycle

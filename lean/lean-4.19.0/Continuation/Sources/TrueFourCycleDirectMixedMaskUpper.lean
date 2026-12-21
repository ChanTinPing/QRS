module

public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped Classical
noncomputable section

/-- For the second internal offer of a diamond, exactly one of the three
queried edges is incident to it. Its survival cannot increase; permit
both other bits to differ and charge them separately. -/
theorem direct_mixed_three_bit_mask_upper (a b c a' b' c' : Bool)
    (hc : c=true→c'=true) :
    (if a && b && c then (1:ℝ) else 0) ≤
      (if a' && b' && c' then 1 else 0) +
      (if a≠a' then 1 else 0) + (if b≠b' then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp_all <;> norm_num

end
end JSP960.TrueFourCycle

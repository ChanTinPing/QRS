module

public import ZigzagMenuFinish
public import ZigzagRepairNextQualified
@[expose] public section

/-!
# Zigzag concentration of the chromatic number

The statement in `Response.Zigzag.Model` uses the uniform law on all
labelled simple graphs. Both conclusions concern the original chromatic
number. The lower bound is uniform in the choice of interval sequence.

* `MenuAnchor.comparison_all` covers phases strictly between 1/3 and 1.
* `Profile.above_comparison` handles the lower phases and the endpoint 1,
  given the transition estimate.
* At 1/3 the second moment is computed on the actual observation fibre.
  `Transition.qualified_window` supplies this estimate at peak exponent 4/3.
* `Transition.from_transition` applies the two comparisons and the
  full-sequence argument, with no restriction on the limiting phase.
-/

namespace Response.Zigzag
open Replica.FibreRepair

/-- The median window and the interval anti-concentration bound for G(n,1/2). -/
theorem conjecture10 : Conjecture10 :=
  Transition.from_transition fun _ _ h _ ep => Transition.qualified_window h ep

theorem zigzag_upper : Upper := conjecture10.1
theorem zigzag_lower : Lower := conjecture10.2

#print axioms Response.Zigzag.conjecture10
#print axioms Response.Zigzag.zigzag_upper
#print axioms Response.Zigzag.zigzag_lower
end Response.Zigzag

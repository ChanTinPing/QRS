module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators
noncomputable section

def degreeGateRelay (R : List ℝ) (z : ℝ) : ℝ :=
  R.foldr (fun w x=>w*(1-x)) z

def degreeGateSecondBit (f : Bool→Bool→ℝ) : ℝ :=
  f true true-f true false-f false true+f false false

def degreeGateEndBit (off : ℝ) (b : Bool) : ℝ := if b then 0 else off

theorem degree_gate_relay_single (R : List ℝ) (u v : ℝ) :
    degreeGateRelay R u-degreeGateRelay R v=(-1:ℝ)^R.length*R.prod*(u-v) := by
  induction R with
  | nil => simp [degreeGateRelay]
  | cons w R ih =>
    simp only [degreeGateRelay,List.foldr_cons,List.length_cons,List.prod_cons,pow_succ]
    change w*(1-degreeGateRelay R u)-w*(1-degreeGateRelay R v)=_
    linear_combination -w*ih

theorem degree_gate_relay_mixed (R : List ℝ) (f : Bool→Bool→ℝ) :
    degreeGateSecondBit (fun l r=>degreeGateRelay R (f l r)) =
      (-1:ℝ)^R.length*R.prod*degreeGateSecondBit f := by
  unfold degreeGateSecondBit
  have h1 := degree_gate_relay_single R (f true true) (f true false)
  have h2 := degree_gate_relay_single R (f false true) (f false false)
  linear_combination h1-h2

theorem degree_gate_fork_mixed (w : ℝ) (l r : Bool→ℝ) :
    degreeGateSecondBit (fun a b=>w*l a*r b) =
      w*(l true-l false)*(r true-r false) := by
  unfold degreeGateSecondBit
  ring

/-- Exact sign for two incomparable marks on a fixed clock realization
of the surviving path skeleton. Both final mark-off differences are
negative, so they cancel in the overall parity. -/
theorem degree_gate_incomparable_path_sign (trunk left right : List ℝ) (w u v : ℝ) :
    degreeGateSecondBit (fun a b=>degreeGateRelay trunk
      (w*degreeGateRelay left (degreeGateEndBit u a)*degreeGateRelay right (degreeGateEndBit v b))) =
    (-1:ℝ)^(trunk.length+left.length+right.length)*
      (trunk.prod*left.prod*right.prod*w*u*v) := by
  rw [degree_gate_relay_mixed,degree_gate_fork_mixed,degree_gate_relay_single,degree_gate_relay_single]
  simp only [degreeGateEndBit,ite_true,Bool.false_eq_true,ite_false,zero_sub,pow_add]
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

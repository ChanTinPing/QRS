module

public import SATReverseCensorMetric
public import SATReverseRoutedMasks
@[expose] public section

/-! At a clause the new reverse record carries two ordered inputs.
Only one descends from the old variable. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

inductive PairCensored (n : ℕ) : List RouteDigit → ShapesAt n → ShapesAt n → Prop where
  | same (v : List RouteDigit) (x : ShapesAt n) : PairCensored n v x x
  | all (x y : ShapesAt n) : PairCensored n [] x y
  | left {v : List RouteDigit} {x y : BareShape n} (h : Censored n v x y) (z : BareShape n) :
      PairCensored n (pairSide false::v) (x,z) (y,z)
  | right {v : List RouteDigit} {x y : BareShape n} (h : Censored n v x y) (z : BareShape n) :
      PairCensored n (pairSide true::v) (z,x) (z,y)

theorem PairCensored.blind {n : ℕ} {v : List RouteDigit} {x y : ShapesAt n}
    (h : PairCensored n v x y) :
    (maskLeft n x.1 v).law.prod (maskRight n x.2 v).law =
      (maskLeft n y.1 v).law.prod (maskRight n y.2 v).law := by
  cases h with
  | same => rfl
  | all => simp [maskLeft,maskRight,full_conceal_law]
  | @left v a b h z =>
    refine congrArg (fun μ => Measure.prod μ (maskRight n z _).law) ?_
    have hr : (pairSide false::v).length-1=v.length := by simp
    rw [maskLeft,maskLeft,ite_eq_right (by simp),ite_eq_right (by simp),hr]
    exact h.blind
  | @right v a b h z =>
    refine congrArg (fun μ => Measure.prod (maskLeft n z _).law μ) ?_
    have hr : (pairSide true::v).length-1=v.length := by simp
    rw [maskRight,maskRight,ite_eq_right (by simp),ite_eq_right (by simp),hr]
    exact h.blind

theorem PairCensored.exhausted {n : ℕ} {v : List RouteDigit} {x y : ShapesAt n}
    (h : PairCensored n v x y) (hl : 2*n+1≤v.length) : x=y := by
  cases h with
  | same => rfl
  | all => simp at hl
  | left h z => rw [h.exhausted (Nat.le_of_succ_le_succ hl)]
  | right h z => rw [h.exhausted (Nat.le_of_succ_le_succ hl)]

#print axioms PairCensored.blind
#print axioms PairCensored.exhausted
end Response.SATModel.ReverseReport

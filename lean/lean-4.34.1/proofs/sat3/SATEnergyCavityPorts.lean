module

public import SATReverseSingleSide
public import SATEnergyHalves
public import SATEnergyPassage
@[expose] public section

/-! XXVI (7)-(9): full cavity priors but only finite forward labels
in the report kernel.  The incoming variable sign is independent and
part of the variable's observation, never part of a clause label. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Boundary ER
variable {d : ℕ}

structure Arms (d : ℕ) where
  left : Bool → BareShape d → Bool → ProbabilityMeasure (Output d)
  right : BareShape d × BareShape d → Bool → ProbabilityMeasure (Output d)

def Arms.read (K : Arms d) : HalfReader d := fun side j =>
  if side then K.right (edgeLastClause d j.2).1 j.2.2.2
  else K.left j.1 (edgeLastVariable d j.2).1 j.2.2.1

theorem Arms.one (K : Arms d) : OneSided K.read := by
  intro s a b hs
  cases s
  · obtain ⟨hs,h⟩ : a.1=b.1 ∧ edgeLastVariable d a.2=edgeLastVariable d b.2 := hs
    exact congrArg₂ (fun x (y : BareShape d × Bool) => K.left x y.1 y.2) hs h
  · exact congrArg (fun y : (BareShape d × BareShape d) × Bool => K.right y.1 y.2)
      (show edgeLastClause d a.2=edgeLastClause d b.2 from hs)

def soup {Q : Type} [MeasurableSpace Q] (p : UnitInterval) (R : Bool → ProbabilityMeasure Q) :
    Measure Q :=
  ENNReal.ofReal p.val • (R true : Measure _) +
    ENNReal.ofReal (1 - p.val) • (R false : Measure _)

structure Lift {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
    (M : Measure X) (p : X → UnitInterval) (R : X → Bool → ProbabilityMeasure Q)
    (ν : SAT.ChannelLaw) where
  post : X → Q → UnitInterval
  measurable : Measurable (Function.uncurry post)
  bayes : ∀ᵐ x ∂M, ∀ T, MeasurableSet T →
    ∫⁻ q in T, ENNReal.ofReal (post x q).val ∂soup (p x) (R x) =
      ENNReal.ofReal (p x).val * (R x true : Measure Q) T
  law : ∀ T, MeasurableSet T → ν.toMeasure T =
    ∫⁻ x, ((soup (p x) (R x)).map (fun q => (p x, post x q))) T ∂M

def Vground := wholeBareLaw.prod (probeMeasure fairBitLaw)
def Cground := wholeBareLaw.prod wholeBareLaw

def Vprior (x : WholeHalf × Bool) : UnitInterval := x.1 0
def Cprior (x : WholeClauseHalf) : UnitInterval := SAT.mult (x.1 0) (x.2 0)
def Arms.v (K : Arms d) (x : WholeHalf × Bool) := K.left x.2 (actualShapeReport d x.1)
def Arms.c (K : Arms d) (x : WholeClauseHalf) := K.right (actualShapeReport d x.1,actualShapeReport d x.2)

abbrev VPost (K : Arms d) (ν : SAT.ChannelLaw) := Lift Vground Vprior K.v ν
abbrev CPost (K : Arms d) (κ : SAT.ChannelLaw) := Lift Cground Cprior K.c κ

def Close (m : ℕ) (ε : ℝ) (ν κ : SAT.ChannelLaw) : Prop :=
  ∀ i j : ℕ, i ≤ m → j ≤ m → |SAT.mixed κ i j - (SAT.mixed ν i j)^2| ≤ ε

/-- The moment form of (9), allowing vanishing total-variation error
    in the directional approximation.  The same two lifts are used
    here and in the score comparison; the endpoints are not swapped. -/
def Products : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Γ : SignedReports n) (h : CountableBayes n Γ) (K : Arms n),
    (∀ s, reportError h.fixed K.read s ≤ δ) →
    ∀ ν κ, VPost K ν → CPost K κ → Close m ε ν κ

#print axioms Arms.one
end Response.SATModel.ReverseReport.Cavity

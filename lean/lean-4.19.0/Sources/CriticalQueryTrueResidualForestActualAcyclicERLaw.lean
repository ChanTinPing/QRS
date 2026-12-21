module

public import CriticalQueryTrueResidualForestActualRosterERMask
public import CriticalQueryTrueResidualForestActualCanonicalRelabelLaw
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section

def nativeAcyclicERForestLaw (r : ℕ) (C : NativeLabelledCycleBlock r)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    FiniteLaw (Finset (nativeForestPositions r C×nativeForestPositions r C)) :=
  mapLaw (forestCanonicalLaw (nativeForestPositions r C) q hq h1) forestCanonicalDirected

def nativeAcyclicERForestEvent (r : ℕ) (C : NativeLabelledCycleBlock r)
    (q : ℝ) (hq : 0<q) (h1 : q<1)
    (B : Finset (nativeForestPositions r C×nativeForestPositions r C)→Prop) : ℝ :=
  eventProb (nativeAcyclicERForestLaw r C q hq h1) B

end
end JSP960.CriticalQuery.Predictable

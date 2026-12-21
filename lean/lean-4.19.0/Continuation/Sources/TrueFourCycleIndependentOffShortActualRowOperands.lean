module

public import TrueFourCycleIndependentOffShortInjectiveTailThreeNativeCosts
public import TrueFourCycleIndependentOffShortActualLocalPortProjection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Original one-orientation retained cell. The physical clock
coefficient is evaluated before any port relaxation. -/
def offShortActualOneOrientedCell
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    Finset DegreeGateHostMarkedObject :=
  let T := liveProposals (physicalCompleteOffers N) G
  (degreeGatePhysicalShortMarkObjects N d J G e.val τ).filter (fun z=>
    offShortOriginalAdmitted T e.val d k τ z.2.1.1 z.2.1.2 ∧
    OffShortInjectiveNativeWindow B L J k z.2.1.1 z.2.1.2 ∧
    ¬DegreeGateClockCone (z.2.1.1,τ) (z.2.1.2,τ) ∧
    ¬DegreeGateClockCone (z.2.1.2,τ) (z.2.1.1,τ) ∧
    (offShortActualFootprintTable N d k G base τ e hSort z.2.1.1 z.2.1.2).fullZero)

def offShortActualOneOrientedRow
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ) : ℝ :=
  ∑ τ∈liveProposals (physicalCompleteOffers N) G, ∑ k∈range (J+1),
    ∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      degreeGateNativeMarkedCoefficient N d G 1 dial z

/-- Enlarged local physical ports at fixed arm lengths. An injective
port is accepted by testing its real footprint size. Its local
same-face mark has already been admitted by the strict sector. -/
def offShortCleanLocalPorts (N d a b : ℕ) (G : Graph) :
    Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).filter (fun p=>
    (offNativePairFootprint p.1 p.2.1.1 p.2.1.2).card=3+a+b ∧
    ¬DegreeGateClockCone (p.2.1.1,p.2.2) (p.2.1.2,p.2.2) ∧
    ¬DegreeGateClockCone (p.2.1.2,p.2.2) (p.2.1.1,p.2.2))

def offShortCleanPortsAtPivot (N d a b : ℕ) (G : Graph) (f : CutEdge G) :
    Finset DegreeGateHostMarkedObject :=
  (offShortCleanLocalPorts N d a b G).filter (fun p=>p.1=f.val)

/-- The finite degree-m coefficient of the common local forcing.
Summing the a,b splits on the same pivot preserves the common sign
(-u)^m, rather than throwing away the true row cancellations. -/
def offShortActualLocalField
    (N d L : ℕ) (G : Graph) (h : ℝ) (m : ℕ) (f : CutEdge G) : ℝ :=
  h⁻¹^(m+1) * ∑ a∈(range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L),
    ((m.choose a:ℕ):ℝ)/(m.factorial:ℝ) *
      ((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ)

/-- This sector retains a positive last common birth, so it does not
have a separate empty-common-root term. That bin is handled outside
the long-trunk retained part. -/
def offShortActualRootField (_N _d _L : ℕ) (G : Graph) :
    ℕ→CutEdge G→ℝ := fun _ _=>0

def offShortActualFiniteKernelRow
    (N d L J : ℕ) (G : Graph) (h : ℝ) (e : CutEdge G) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
  let S := degreeGateNormHorizon h
  ∫ u in (0:ℝ)..S,∑ k∈range J, ((-1:ℝ)^k*offFreshDividedPower k (S-u))*
    (∑ f : CutEdge G,((physicalTransition G T hw h)^k) (Pi.single f 1) e *
      (∑ m∈range (2*L+1),(-u)^m*offShortActualLocalField N d L G h m f))

def offShortActualInfiniteKernelRow
    (N d L : ℕ) (G : Graph) (h : ℝ) (e : CutEdge G) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
  let S := degreeGateNormHorizon h
  ∫ u in (0:ℝ)..S,∑ f : CutEdge G,
    (exp ℝ ((-(S-u)) • physicalTransition G T hw h)) (Pi.single f 1) e *
      (∑ m∈range (2*L+1),(-u)^m*offShortActualLocalField N d L G h m f)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

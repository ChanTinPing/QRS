module

public import SATReverseActualPathPrices
public import SATReverseBareConcealment
@[expose] public section

/-! Define both completed word kernels along the same path of original
ordered sockets. The inactive sign is not charged. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev LiteralPath (d : ℕ) := WordPath (SignedLiteralEdgeReport d)

structure PhysicalCut (d : ℕ) (q : LiteralEdgeReport d) where
  v : BareConcealment d (edgeLastVariable d q).1
  l : BareConcealment d (edgeLastClause d q).1.1
  r : BareConcealment d (edgeLastClause d q).1.2

abbrev PhysicalCuts (d : ℕ) :=
  ∀ a b : SignedLiteralEdgeReport d, LiteralPath d a b → PhysicalCut d b.2

def afterRoute {d : ℕ} {a b : SignedLiteralEdgeReport d} (s : Bool)
    (p : LiteralPath d a b) : Bool :=
  p.sideRoute.foldl (fun _ t=> !t) s

def physicalWordComparison (d : ℕ) (s : Bool) (F : PhysicalCuts d) :
    WordComparison (SignedLiteralEdgeReport d) where
  law a b p t :=
    if t=afterRoute s p then
      if t then clauseForwardContinuation d b.1 b.2 (F a b p).v.law
      else variableForwardContinuation d b.1 b.2 ((F a b p).l.law.prod (F a b p).r.law)
    else markContinuation ((nativeLiteralWordSides d).law t) b
  prob a b p t := by
    split
    · split
      · exact clauseForwardContinuation_probability _ _ _ _
      · exact variableForwardContinuation_probability _ _ _ _
    · let W := nativeLiteralWordSides d
      let _ : IsFiniteMeasure (wordSocketLaw (W.law t)) := (W.same t).symm ▸ W.finitePorts
      exact markContinuation_probability (W.law t) b

def physicalPathCharge (d : ℕ) (s : Bool) (F : PhysicalCuts d)
    (a b : SignedLiteralEdgeReport d) (p : LiteralPath d a b) :=
  let C := physicalWordComparison d s F
  let W := nativeLiteralWordSides d
  let t := afterRoute s p
  klDiv (markContinuation (W.law t) b) (C.law a b p t)

theorem physicalPathCharge_bound (d : ℕ) (s : Bool) (F : PhysicalCuts d)
    (a b : SignedLiteralEdgeReport d) (p : LiteralPath d a b) (t : Bool) :
    klDiv (markContinuation ((nativeLiteralWordSides d).law t) b)
      ((physicalWordComparison d s F).law a b p t) ≤ physicalPathCharge d s F a b p := by
  by_cases h : t=afterRoute s p
  · subst t
    exact le_rfl
  · let W := nativeLiteralWordSides d
    let _ : IsFiniteMeasure (wordSocketLaw (W.law t)) := (W.same t).symm ▸ W.finitePorts
    let _ : IsProbabilityMeasure (markContinuation (W.law t) b) :=
      markContinuation_probability (W.law t) b
    simp only [physicalWordComparison,ite_eq_right h]
    change klDiv (markContinuation (W.law t) b) (markContinuation (W.law t) b) ≤ _
    simp

theorem physicalHistory_KL (d D R n : ℕ) (s : Bool) (F : PhysicalCuts d) :
    let W := nativeLiteralWordSides d
    let C := physicalWordComparison d s F
    (∑' a,W.portMass a * klDiv (markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) n)
        (markedTrace (comparedQueueKernel W C D R s a) n)) ≤
    ∑ k∈range (R+1),∑' b,W.portMass b*
      actualRouteRead W (nativeAlternating k s).reverse b
        (fun a q=>physicalPathCharge d s F a b q.reverse) :=
  comparedQueueKernel_charge _ _ _ _ _ _ _ (physicalPathCharge_bound d s F)

#print axioms physicalHistory_KL
end Response.SATModel.ReverseReport

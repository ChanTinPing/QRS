module

public import SATReverseWeightedDrop
public import SATReverseVanishingTV
public import SATReverseClauseSignRelease
public import SATReverseActualBareMatched
@[expose] public section

/-! The same oriented blind response evaluated at the two incoming
bit values. The maximum over signs is outside the TV and inside the
expectation: it costs no factor in the recurrence. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ}

def signedTerminal (s : Bool) (x : VariableLabel d) (y : ClauseLabel d) :
    SignedLiteralEdgeReport d :=
  (s,literalEdgeReportFromLast d ((x.1,y.1),(x.2,y.2)))

theorem signedTerminal_live (a : SignedLiteralEdgeReport d) (ha : Live a) :
    a = signedTerminal a.1 (edgeLastVariable d a.2) (edgeLastClause d a.2) :=
  Prod.ext rfl (liveEdge_last d a ha)

def forwardVar (K : HalfReader d) (s : Bool) (x : VariableLabel d) (j : Bool) :=
  K false (signedTerminal s x ((x.1,x.1),j))

def forwardCla (K : HalfReader d) (s : Bool) (y : ClauseLabel d) (i : Bool) :=
  K true (signedTerminal s (y.1.1,i) y)

def BitBlind (K : HalfReader d) : Prop := ∀ s a b,Agrees d s [] a b → K s a = K s b

theorem BitBlind.variable {K : HalfReader d} (h : BitBlind K)
    (s : Bool) (x : VariableLabel d) (y : ClauseLabel d) :
    K false (signedTerminal s x y) = forwardVar K s x y.2 := by
  apply h
  exact ⟨rfl,rfl,fun k=>⟨rfl,PairCensored.all _ _⟩⟩

theorem BitBlind.clause {K : HalfReader d} (h : BitBlind K)
    (s : Bool) (x : VariableLabel d) (y : ClauseLabel d) :
    K true (signedTerminal s x y) = forwardCla K s y x.2 := by
  apply h
  exact ⟨rfl,rfl,fun k=>⟨rfl,Censored.all _ _ _⟩⟩

theorem BitBlind.variable_live {K : HalfReader d} (h : BitBlind K)
    (a : SignedLiteralEdgeReport d) (ha : Live a) :
    K false a = forwardVar K a.1 (edgeLastVariable d a.2) a.2.2.2 :=
  (congrArg (K false) (signedTerminal_live a ha)).trans (h.variable _ _ _)

theorem BitBlind.clause_live {K : HalfReader d} (h : BitBlind K)
    (a : SignedLiteralEdgeReport d) (ha : Live a) :
    K true a = forwardCla K a.1 (edgeLastClause d a.2) a.2.2.1 :=
  (congrArg (K true) (signedTerminal_live a ha)).trans (h.clause _ _ _)

def gapSign (L : Bool → Bool → ProbabilityMeasure (Output d)) (s : Bool) :=
  jointEventTV (L s false : Measure (Output d)) (L s true : Measure (Output d))

def gap (L : Bool → Bool → ProbabilityMeasure (Output d)) :=
  max (gapSign L false) (gapSign L true)

theorem gap_range (L : Bool → Bool → ProbabilityMeasure (Output d)) :
    gap L ∈ Icc 0 1 :=
  ⟨(jointEventTV_nonneg ..).trans (le_max_left _ _),
    max_le (jointEventTV_le_one ..) (jointEventTV_le_one ..)⟩

theorem gap_upper (L : Bool → Bool → ProbabilityMeasure (Output d)) (s : Bool) :
    gapSign L s ≤ gap L := by
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

def variableGap (K : HalfReader d) (x : BareShape d) :=
  gap fun s=>forwardVar K s (x,false)

def clauseGap (K : HalfReader d) (y : ShapesAt d) :=
  gap fun s=>forwardCla K s (y,false)

def realVariableGap (K : HalfReader d) (x : WholeHalf) := variableGap K (actualShapeReport d x)
def realClauseGap (K : HalfReader d) (p : WholeHalf × WholeHalf) :=
  clauseGap K (actualShapeReport d p.1,actualShapeReport d p.2)

theorem measure_gapV (K : HalfReader d) : Measurable (realVariableGap K) :=
  (measurable_of_countable (variableGap K)).comp (actualShapeReport_measurable d)

theorem measure_gapC (K : HalfReader d) : Measurable (realClauseGap K) :=
  (measurable_of_countable (clauseGap K)).comp
    (((actualShapeReport_measurable d).comp measurable_fst).prodMk
      ((actualShapeReport_measurable d).comp measurable_snd))

theorem paid_real_drop (K : HalfReader d) (eV eC : ℝ)
    (hV : variablePayment bareRound wholeBareLaw (realVariableGap K) ≤
      clausePayment bareRound wholeBareLaw (realClauseGap K) + eV)
    (hC : clausePayment bareRound wholeBareLaw (realClauseGap K) ≤
      clausePayment bareRound wholeBareLaw (clauseStep bareRound (realVariableGap K)) + eC) :
    variablePayment bareRound wholeBareLaw (realVariableGap K) ≤ (100/3)*(eV+eC) :=
  weighted_eliminate _ _ (measure_gapV K) (fun _=>gap_range _) _ _ hV hC

#print axioms paid_real_drop
end Response.SATModel.ReverseReport

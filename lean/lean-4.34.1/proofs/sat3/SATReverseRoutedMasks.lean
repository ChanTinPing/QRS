module

public import SATReversePrefixToll
public import SATReverseActualHistoryCost
public import SATReverseStartLimit
@[expose] public section

/-! Actual deterministic masks. Only the rank inside a sign arm and
the child rank in a clause are used; preceding aperture decisions are
not additional conditioning data. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def literalAddr (n : ℕ) : ExitCode (SignedLiteralEdgeReport n) RouteDigit := reverseAddr Prod.fst

def maskLeft (n : ℕ) (a : BareShape n) (v : List RouteDigit) : BareConcealment n a :=
  if v.length=0 then BareConcealment.conceal n a
  else (menuAt n (v.length-1)).2.prefixRead a (pairSide false) v

def maskRight (n : ℕ) (a : BareShape n) (v : List RouteDigit) : BareConcealment n a :=
  if v.length=0 then BareConcealment.conceal n a
  else (menuAt n (v.length-1)).2.prefixRead a (pairSide true) v

def cutByCode (n : ℕ) (q : LiteralEdgeReport n) (v : List RouteDigit) : PhysicalCut n q where
  v := (menuAt n v.length).2.read (edgeLastVariable n q).1 v
  l := maskLeft n (edgeLastClause n q).1.1 v
  r := maskRight n (edgeLastClause n q).1.2 v

def ancestorCuts (n : ℕ) : PhysicalCuts n :=
  fun _ b p=>cutByCode n b.2 ((literalAddr n).path p.reverse)

theorem ancestorCuts_reverse (n : ℕ) (a b : SignedLiteralEdgeReport n)
    (p : LiteralPath n b a) :
    ancestorCuts n a b p.reverse=cutByCode n b.2 ((literalAddr n).path p) := by
  rw [ancestorCuts,WordPath.reverse_reverse]

theorem ExitCode.word_length {J A : Type} (E : ExitCode J A) {a b : J} (p : WordPath J a b) :
    (E.path p).length=p.sideRoute.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [path,WordPath.sideRoute,List.length_cons,List.length_cons,ih]

theorem cutBill_legal_route (n : ℕ) (s : Bool) (r : List Bool)
    (a b : SignedLiteralEdgeReport n) (p : LiteralPath n b a) (hp : p.sideRoute=r) :
    cutBill n b.2 (ancestorCuts n a b p.reverse) (afterRoute s p.reverse)=
      cutBill n b.2 (cutByCode n b.2 ((literalAddr n).path p))
        (r.reverse.foldl (fun _ t=> !t) s) := by
  rw [ancestorCuts_reverse,afterRoute,WordPath.sideRoute_reverse,hp]

theorem variableCut_full_rate (n : ℕ) (q : LiteralEdgeReport n) (v : List RouteDigit) :
    let c := edgeLastClause n q
    let a := edgeLastVariable n q
    let g := directlyRead (clauseFixedCavity n c) (interiorized clauseFieldVal) a.2 n
    cutBill n q (cutByCode n q v) true =
      clauseCavityRecordLaw (clauseLabelCell n c) * (actualShapeMass n a.1 *
      g (finiteBareCell n a.1) ((menuAt n v.length).2.read a.1 v).law) := by
  simp only [cutBill,ite_true,eq_self,cutByCode,directlyRead]
  rw [mul_assoc]

theorem clauseCut_zero (n : ℕ) (q : LiteralEdgeReport n) :
    let c := edgeLastClause n q
    let a := edgeLastVariable n q
    cutBill n q (cutByCode n q []) false =
      variableCavityRecordLaw (variableLabelCell n a) *
        rootPairToll n (variableFixedCavity n a) (interiorized variableFieldVal) c.1.1 c.1.2 c.2 := by
  simp only [cutBill,cutByCode,maskLeft,maskRight,List.length_nil,ite_true,eq_self,
    Bool.false_eq_true,ite_false]
  rw [full_conceal_law,full_conceal_law,mul_assoc]
  rfl

#print axioms cutBill_legal_route
#print axioms variableCut_full_rate
#print axioms clauseCut_zero
end Response.SATModel.ReverseReport

module

public import SATReverseClauseMaskSplit
public import SATReverseLabelsPayment
@[expose] public section

/-! Bound the entire marked address charge on a fixed edge by the
menu at the same level. No dependence on the queue horizon or degree
cutoff enters these prices. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def directLevel (n r : ℕ) (a : VariableLabel n) (c : ClauseLabel n) :=
  clauseCavityRecordLaw (clauseLabelCell n c) *
    (menuAt n r).2.toll
      (directlyRead (clauseFixedCavity n c) (interiorized clauseFieldVal) a.2 n) a.1

def armLevel (n r : ℕ) (a : VariableLabel n) (s t : BareShape n) (b : Bool) :=
  actualShapeMass n t * (menuAt n r).2.toll
    (alongside (variableFixedCavity n a) (interiorized variableFieldVal)
      (finiteBareCell n t) (cutRead n) b n) s

def pairLevel (n : ℕ) (a : VariableLabel n) (c : ClauseLabel n) : ℕ→ℝ≥0∞
  | 0 => variableCavityRecordLaw (variableLabelCell n a) *
      rootPairToll n (variableFixedCavity n a) (interiorized variableFieldVal) c.1.1 c.1.2 c.2
  | r+1 => variableCavityRecordLaw (variableLabelCell n a) *
      (armLevel n r a c.1.1 c.1.2 c.2 + armLevel n r a c.1.2 c.1.1 c.2)

theorem route_cost_mono {J : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    (W : ActualWordSides J) (r : List Bool) (b : J) (F G : ∀ a,WordPath J b a→ℝ≥0∞)
    (h : ∀ a (p : WordPath J b a),p.sideRoute=r→F a p=G a p) :
    actualRouteRead W r b F=actualRouteRead W r b G := by
  rw [actualRouteRead_sum,actualRouteRead_sum]
  refine tsum_congr fun p=>congrArg (fun z=>p.val.2.mass W*z) (h _ _ p.property)

theorem directLevel_bound (n : ℕ) (r : List Bool) (b : SignedLiteralEdgeReport n) :
    let E := literalAddr n
    let W := nativeLiteralWordSides n
    actualRouteRead W r b (fun _ p=>cutBill n b.2 (cutByCode n b.2 (E.path p)) true) ≤
    directLevel n r.length (edgeLastVariable n b.2) (edgeLastClause n b.2) := by
  intro E W
  let a := edgeLastVariable n b.2
  let c := edgeLastClause n b.2
  let M := (menuAt n r.length).2
  let ξ := clauseFixedCavity n c
  let _ : IsFiniteMeasure ξ := by unfold ξ clauseFixedCavity reportCavity; infer_instance
  let g := directlyRead ξ (interiorized clauseFieldVal) a.2 n
  let z := clauseCavityRecordLaw (clauseLabelCell n c)
  let H := fun (_t : SignedLiteralEdgeReport n) (p : LiteralPath n b _t)=>
    actualShapeMass n a.1 * g (finiteBareCell n a.1) (M.read a.1 (E.path p)).law
  refine le_trans (le_of_eq (route_cost_mono W r b _ (fun t p=>z*H t p) ?_)) ?_
  · intro t p hp
    rw [variableCut_full_rate,E.word_length,hp]
  · rw [routeCharge_scaled]
    exact mul_le_mul' le_rfl (M.toll_bound W E r b a.1 g
      (fun ν=>reverseRefreshBill_retain ξ _ ν _ _))

theorem armLevel_bound (n k : ℕ) (r : List Bool) (b : SignedLiteralEdgeReport n)
    (a : VariableLabel n) (s t : BareShape n) (w h : Bool) :
    let E := literalAddr n
    let W := nativeLiteralWordSides n
    actualRouteRead W r b (fun _ p=>actualShapeMass n t *
      prefixedHalf n k (variableFixedCavity n a) (interiorized variableFieldVal)
        s t w h (E.path p)) ≤ armLevel n k a s t w := by
  intro E W
  let ξ := variableFixedCavity n a
  let _ : IsFiniteMeasure ξ := by unfold ξ variableFixedCavity reportCavity; infer_instance
  let g := alongside ξ (interiorized variableFieldVal) (finiteBareCell n t) (cutRead n) w n
  rw [routeCharge_scaled]
  exact mul_le_mul' le_rfl ((menuAt n k).2.prefix_bound W E r b s (pairSide h) g
    (alongside_same n ξ (interiorized variableFieldVal) t w))

#print axioms directLevel_bound
#print axioms armLevel_bound
end Response.SATModel.ReverseReport

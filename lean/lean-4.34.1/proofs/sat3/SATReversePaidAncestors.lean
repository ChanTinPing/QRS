module

public import SATReverseRoutedPrices
@[expose] public section

noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem pairLevel_bound (n : ℕ) (r : List Bool) (b : SignedLiteralEdgeReport n) :
    let E := literalAddr n
    let W := nativeLiteralWordSides n
    actualRouteRead W r b (fun _ p=>cutBill n b.2 (cutByCode n b.2 (E.path p)) false) ≤
    pairLevel n (edgeLastVariable n b.2) (edgeLastClause n b.2) r.length := by
  intro E W
  cases r with
  | nil =>
    rw [actualRouteRead,ExitCode.path,clauseCut_zero]
    exact le_rfl
  | cons v r =>
    let a := edgeLastVariable n b.2
    let c := edgeLastClause n b.2
    let ξ := variableFixedCavity n a
    let _ : IsFiniteMeasure ξ := by unfold ξ variableFixedCavity reportCavity; infer_instance
    let x := interiorized variableFieldVal
    let z := variableCavityRecordLaw (variableLabelCell n a)
    let H := fun (s t : BareShape n) (h : Bool) (u : SignedLiteralEdgeReport n)
      (p : LiteralPath n b u)=>actualShapeMass n t * prefixedHalf n r.length ξ x s t c.2 h (E.path p)
    let L := H c.1.1 c.1.2 false
    let R := H c.1.2 c.1.1 true
    refine le_trans (le_of_eq (route_cost_mono W (v::r) b _
      (fun u p=>z*(L u p+R u p)) ?_)) ?_
    · intro u p hp
      have hv : (E.path p).length=r.length+1 := by rw [E.word_length,hp,List.length_cons]
      exact (mul_assoc z _ _).trans (congrArg (fun t=>z*t)
        (split_prefixed n r.length ξ x c.1.1 c.1.2 c.2 (E.path p) hv))
    · rw [routeCharge_scaled,routeCharge_add]
      exact mul_le_mul' le_rfl (add_le_add
        (armLevel_bound n r.length (v::r) b a c.1.1 c.1.2 c.2 false)
        (armLevel_bound n r.length (v::r) b a c.1.2 c.1.1 c.2 true))

def paidAncestor (n k : ℕ) (t : LastTriple n) :=
  signIntensity t.1 * (directLevel n k t.2.1 t.2.2 + pairLevel n t.2.1 t.2.2 k)

theorem alternating_length (k : ℕ) (s : Bool) : (nativeAlternating k s).length=k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [nativeAlternating,List.length_cons,ih]

theorem actualAddressBill_le (n k : ℕ) (s : Bool) (b : SignedLiteralEdgeReport n) :
    actualAddressBill n s (ancestorCuts n) k b ≤ paidAncestor n k (lastTriple n b) := by
  unfold actualAddressBill paidAncestor lastTriple
  split
  · exact bot_le
  let r := (nativeAlternating k s).reverse
  let W := nativeLiteralWordSides n
  let t := r.reverse.foldl (fun _ t=> !t) s
  have he : r.length=k := by unfold r; rw [List.length_reverse,alternating_length]
  refine mul_le_mul' le_rfl ?_
  refine le_trans (le_of_eq (route_cost_mono W r b _
    (fun _ p=>cutBill n b.2 (cutByCode n b.2 ((literalAddr n).path p)) t)
      (fun a p hp=>cutBill_legal_route n s r a b p hp))) ?_
  generalize t=t₀
  cases t₀ with
  | true =>
    have hh := directLevel_bound n r b
    dsimp only at hh
    rw [he] at hh
    exact hh.trans (le_add_of_nonneg_right bot_le)
  | false =>
    have hh := pairLevel_bound n r b
    dsimp only at hh
    rw [he] at hh
    exact hh.trans (le_add_of_nonneg_left bot_le)

theorem actualAddressBill_sum (n k : ℕ) (s : Bool) :
    (∑' b,actualAddressBill n s (ancestorCuts n) k b)≤∑' t,paidAncestor n k t := by
  apply lastTriple_pay n
  · intro a ha
    rw [actualAddressBill,ite_eq_left ha]
  · exact fun a _=>actualAddressBill_le n k s a

#print axioms pairLevel_bound
#print axioms actualAddressBill_sum
end Response.SATModel.ReverseReport

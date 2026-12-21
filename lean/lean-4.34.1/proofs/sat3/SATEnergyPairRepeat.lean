module

public import SATEnergyExplorationScale
public import Response.SATGraph.Cells
@[expose] public section

/-!
# Two genuine matching reads to the same owner are rare

At a fixed pair of distinct clause ports, first reveal the physical mate
of the first port. The second source stays unpinned on the bipartite
side. The chance its visible mate has the first mate's variable owner
is controlled by that *real* conditional pool, no independent pairing.
The estimate includes outcomes where the first port was a hole; it
therefore bounds the event where both displayed names really repeat.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph

variable {S A V : Type} [Fintype S] [Fintype A]
  {rev : A → A} {col : S → A} {stock : A → ℕ}

def twoSourcePolicy (a b : S) (h : List (S × S)) : S := if h.isEmpty then a else b

omit [Fintype S] [Fintype A] in
theorem twoSource_trace (P : Pairing rev col) (a b : S) :
    mateTrace P (twoSourcePolicy a b) 1 = [(a,P.mate a)] := by
  simp [mateTrace,twoSourcePolicy]

omit [Fintype S] [Fintype A] in
theorem twoSource_next (P : Pairing rev col) (a b : S) :
    twoSourcePolicy a b (mateTrace P (twoSourcePolicy a b) 1) = b := by
  simp [twoSource_trace,twoSourcePolicy]

def physicalOwnerCoincidence (owner : S → V) (a b : S) (Q : Pairing.Pool rev col stock) : ℝ :=
    if Q.val.Hole b then 0 else if owner (Q.val.mate b) = owner (Q.val.mate a) then 1 else 0

set_option maxHeartbeats 1000000 in
theorem actual_two_sources_repeat [Nonempty (Pairing.Pool rev col stock)]
    (a b : S) (hab : a ≠ b)
    (sameSide : ∀ Q : Pairing.Pool rev col stock, Q.val.mate a ≠ b)
    (opposite : rev (col b) ≠ col b)
    (C H : ℕ) (hgap : H+2 < C)
    (hH : stock (col b) ≤ H) (hC : C ≤ Fintype.card (AllColour col (col b)))
    (hC' : C ≤ Fintype.card (FullOpposite rev col b))
    (owner : S → V) (d : ℕ)
    (hdeg : ∀ v, (Finset.univ.filter (fun s => owner s = v)).card ≤ d) :
    Probe.avg (Probe.uniform (Pairing.Pool rev col stock)) (physicalOwnerCoincidence owner a b) ≤
      (H:ℝ) / ((C:ℝ)-2) + (2+(d:ℝ)) / (C:ℝ) := by
  let μ := Probe.uniform (Pairing.Pool rev col stock)
  let first (Q : Pairing.Pool rev col stock) := Q.val.mate a
  let test (y : S) (Q : Pairing.Pool rev col stock) : ℝ :=
    if Q.val.Hole b then 0 else if owner (Q.val.mate b) = owner y then 1 else 0
  let bound := (H:ℝ) / ((C:ℝ)-2) + (2+(d:ℝ)) / (C:ℝ)
  change Probe.avg μ (fun Q => test (first Q) Q) ≤ bound
  rw [← Response.SATGraph.label_avg μ first test]
  refine (Probe.mono _ (g := fun _ => bound) (fun y => ?_)).trans_eq (Probe.avg_const _ _)
  let P₀ := Classical.choice (Response.SATGraph.witness μ first y)
  let P := P₀.val
  let next := twoSourcePolicy a b
  have hx : traceSource P next 1 = b := twoSource_next P.val a b
  have hy : P.val.mate a = y.val := P₀.property
  have hfresh : traceSource P next 1 ∉ tracePins P.val next 1 := by
    rw [hx]
    simp [tracePins,next,twoSource_trace,Ne.symm hab,Ne.symm (sameSide P)]
  have hright (Q : Pairing.Pool rev col stock) :
      mateTrace Q.val next 1 = mateTrace P.val next 1 ↔ first Q = y.val := by
    simp [next,twoSource_trace,first,hy]
  have hK : keep (fun Q => mateTrace Q.val next 1 = mateTrace P.val next 1) =
      keep (fun Q => first Q = y.val) := by
    exact congrArg keep (funext fun Q => propext (hright Q))
  have hc := actual_adaptive_class_floor P next 1 C H hfresh (by rw [hx]; exact opposite)
    (by rw [hx]; exact hH) (by rw [hx]; exact hC) (by rw [hx]; exact hC')
    (by omega : H+2*1<C) owner {owner y.val} d
    (fun v _ => hdeg v) (fun _ => 0) 1 0
    (fun _ => le_rfl) (fun _ => zero_le_one) zero_le_one le_rfl le_rfl zero_le_one
  have he : |Probe.avg (Pins.after μ (keep (fun Q => first Q = y.val))) (test y.val)| ≤ bound := by
    dsimp only at hc
    simp only [hx,hK,Finset.mem_singleton,Probe.avg_const,sub_zero,Nat.cast_one,mul_one,
      Finset.card_singleton,one_mul] at hc
    exact hc
  have hsel : Probe.avg (inCell μ first y) (fun w => test y.val w.val) =
      Probe.avg (Pins.after μ (keep (fun Q => first Q = y.val))) (test y.val) :=
    Response.SATGraph.avg_select _ _
  rw [hsel]
  exact (le_abs_self _).trans he

#print axioms twoSource_trace
#print axioms twoSource_next
#print axioms actual_two_sources_repeat
end Response.SATModel.EnergyBridge

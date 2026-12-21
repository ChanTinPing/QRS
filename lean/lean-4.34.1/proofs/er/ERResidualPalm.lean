module

public import ERResidualNomination
@[expose] public section

/-! Return from actual weighted nominations to the original hidden
inventory, keeping the price conditional on the whole observed graph. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]
    {D : Type} [Fintype D] (tag : S → Y → D)

def actualRecord (x : b.Hidden) (a : ActualPins T S A) : PhysicalRecord T Y S A :=
  (b.label (b.raw x),(b.state x).adj,a)

def recordTest (f : D → PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) (d : D) (x : b.Hidden) :=
  avg (actualStagePins b T (b.raw x)) fun a =>
    f d (actualRecord b T x a) (hiddenAfter (physicalJoint b T b.original) (actualRecord b T x a))

omit [NeZero H] in
theorem physical_hidden (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    physicalRead b T b.original f =
      avg b.original (fun x => avg (actualStagePins b T (b.raw x)) fun a =>
        f (actualRecord b T x a)
          (hiddenAfter (physicalJoint b T b.original) (actualRecord b T x a))) := by
  let J := physicalJoint b T b.original
  change avg (observeJoint J) _ = _
  rw [observe_read]
  unfold J physicalJoint
  rw [avg_push,avg_mix]
  simp only [actualPinnedStageEmission,avg_push]
  rfl

omit [Fintype Y] [Nonempty A] [NeZero T] in
theorem graph_at_hidden (x : b.Hidden) (a : ActualPins T S A) (f : S → ℝ) :
    avg (graphDraw H (actualRecord b T x a)) f =
      (∑ r : S, if (∀ z, ¬(b.state x).adj r z) then f r else 0) / H := by
  have hc : Fintype.card (Fin H) = Fintype.card {s : S // ∀ z, ¬(b.state x).adj s z} := by
    refine ((Fintype.card_fin H).trans (b.holes_correct x).symm).trans ?_
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  let e := Fintype.equivOfCardEq hc
  have eq : (∑ i : Fin H, f (graphHole H (b.state x).adj i)) =
      ∑ r : {s : S // ∀ z, ¬(b.state x).adj s z}, f r.val := by
    apply Fintype.sum_equiv e
    intro i
    rw [graphHole,dite_eq_left hc]
  rw [graphDraw,avg_push]
  change (∑ i : Fin H, (Fintype.card (Fin H):ℝ)⁻¹*f (graphHole H (b.state x).adj i)) = _
  rw [← mul_sum,eq,Fintype.card_fin,← sum_filter,← sum_subtype_eq_sum_filter,div_eq_inv_mul]
  simp

def groupRate (x : b.Hidden) (d : D) :=
  (∑ r ∈ univ.filter (fun r => tag r (b.label (b.raw x)) = d),
    if (b.state x).Hole r then (1:ℝ) else 0) / H

omit [NeZero T] [Fintype Y] [Nonempty A] in
theorem graph_group (x : b.Hidden) (a : ActualPins T S A) (f : D → ℝ) :
    avg (graphDraw H (actualRecord b T x a)) (fun r => f (tag r (b.label (b.raw x)))) =
      ∑ d, groupRate b tag x d * f d := by
  rw [graph_at_hidden]
  simp only [groupRate,div_mul_eq_mul_div,← sum_div,sum_mul,sum_filter]
  rw [sum_comm]
  refine congrArg (· / (H:ℝ)) (sum_congr rfl fun r _ => ?_)
  by_cases hr : ∀ z, ¬(b.state x).adj r z <;> simp [Pairing.Hole,hr]

#print axioms graph_group
end Response.ERLower.Macro

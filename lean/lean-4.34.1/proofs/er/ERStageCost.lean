module

public import ERTagEntropy
public import Response.ERLower.PhysicalReference
@[expose] public section

/-! The exact public mixture cost of the observed unlabelled pairs.
Each step adds one macro and leaves the number of hidden slots fixed. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ}

variable (P : Stages X b h)

theorem cost_eq (t : ℕ) (size : h ≤ t*b) :
    cost μ P t = t*entropy μ + singleVolume (t*b-h) (2*h) - entropy (observed μ P t) := by
  rw [observed,chain,public_entropy,cost]
  unfold flatCost
  rw [Response.SATGraph.avg_sub,avg_const,decoder_reference_volume size]
  ring

def increment (t : ℕ) :=
  entropy (observed μ P t) + entropy μ + singleMarks (t*b-h) b - entropy (observed μ P (t+1))

theorem cost_step (t : ℕ) (size : h+b ≤ t*b) :
    cost μ P (t+1) - cost μ P t ≤ increment μ P t +
      singleBoundary (t*b-h-b) b (2*h) := by
  have eq : (t+1)*b = t*b+b := by rw [Nat.add_mul,one_mul]
  rw [cost_eq μ P _ (by omega),cost_eq μ P t (by omega)]
  have vol := single_volume_gap (t*b-h-b) b (2*h)
  rw [show t*b-h-b+b=t*b-h by omega,show t*b-h+b=(t+1)*b-h by omega] at vol
  unfold increment
  push_cast
  linarith only [vol]

theorem cost_steps (s T : ℕ) (size : h+b ≤ s*b) :
    cost μ P (s+T) ≤ cost μ P s + (∑ t ∈ range T, increment μ P (s+t)) +
      T * singleBoundary (s*b-h-b) b (2*h) := by
  have step (t : ℕ) : cost μ P (s+t+1) - cost μ P (s+t) ≤
      increment μ P (s+t) + singleBoundary (s*b-h-b) b (2*h) := by
    have le : s*b ≤ (s+t)*b := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    apply (cost_step μ P _ (size.trans le)).trans
    apply add_le_add le_rfl
    unfold singleBoundary
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact add_le_add (Nat.cast_le.mpr (by omega)) le_rfl
  have bound := sum_le_sum (s:=range T) (fun t _ => step t)
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul] at bound
  have telesc : (∑ t ∈ range T, (cost μ P (s+t+1) - cost μ P (s+t))) =
      cost μ P (s+T) - cost μ P s := by
    simpa only [← Nat.add_assoc, Nat.add_zero] using
      sum_range_sub (fun t => cost μ P (s+t)) T
  rw [telesc] at bound
  linarith only [bound]

#print axioms cost_steps
end Response.ERLower.Macro

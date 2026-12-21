module

public import ERStageDecode
@[expose] public section

/-! Side information is retained at consecutive stages. When the entropy
differences telescope only the last transcript needs to be paid for. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ} (P : Stages X b h)

abbrev Visible (X : Type) (b h n : ℕ) := (Fin n → X) × ObservedPairs (n*b) h

structure Pins (X : Type) (b h : ℕ) where
  Y : ℕ → ℕ → Type
  finite : ∀ n t, Fintype (Y n t)
  sample : ∀ n t, Visible X b h n → Probe.Law (Y n t)

attribute [instance] Pins.finite

variable (f : Pins X b h)

def withPins (n t : ℕ) := joint (observed μ P n) (f.sample n t)

def pinGain (n t : ℕ) := entropy (withPins μ P f n t) - entropy (observed μ P n)

theorem gain_bounds (n t : ℕ) :
    0 ≤ pinGain μ P f n t ∧ pinGain μ P f n t ≤ log (Fintype.card (f.Y n t):ℝ) := by
  let q := observed μ P n
  let K := f.sample n t
  have ne {U : Type} [Fintype U] (p : Probe.Law U) : Nonempty U := by
    by_contra! h
    have := p.total
    simp at this
  let : Nonempty (f.Y n t) := ne (K (Classical.choice (ne q)))
  rw [pinGain,withPins,chain,add_sub_cancel_left]
  constructor
  · apply Probe.nonneg
    intro x
    unfold entropy
    rw [← sum_neg_distrib]
    exact sum_nonneg fun y _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      ((K x).nonneg y) (log_nonpos ((K x).nonneg y) (max_one _ _)))
  · have a := Probe.nonneg q (fun x => flatCost_nonneg (K x))
    unfold flatCost at a
    rw [Response.SATGraph.avg_sub,avg_const] at a
    exact sub_nonneg.mp a

def pinnedIncrement (n t : ℕ) :=
  entropy (withPins μ P f n t) + entropy μ + singleMarks (n*b-h) b -
    entropy (withPins μ P f (n+1) t)

theorem sum_pinned (s L t : ℕ) :
    (∑ j ∈ range L, increment μ P (s+j)) ≤
      (∑ j ∈ range L, pinnedIncrement μ P f (s+j) t) +
        log (Fintype.card (f.Y (s+L) t):ℝ) := by
  have eq (j : ℕ) : increment μ P (s+j) = pinnedIncrement μ P f (s+j) t +
      (pinGain μ P f (s+(j+1)) t - pinGain μ P f (s+j) t) := by
    rw [← Nat.add_assoc]
    unfold increment pinnedIncrement pinGain
    ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_range_sub (fun j => pinGain μ P f (s+j) t), Nat.add_zero]
  exact add_le_add le_rfl ((sub_le_self _ (gain_bounds μ P f s t).1).trans
    (gain_bounds μ P f (s+L) t).2)

def pinnedTicket (n t : ℕ) (size : b ≤ n*b-h) :=
  joint (ticket μ P n size) (fun u => f.sample n t u.1)

theorem pinnedTicket_entropy (n t : ℕ) (size : b ≤ n*b-h) :
    entropy (pinnedTicket μ P f n t size) =
      entropy (withPins μ P f n t) + entropy μ + singleMarks (n*b-h) b := by
  rw [pinnedTicket,chain,ticket_entropy,withPins,chain]
  unfold ticket
  rw [avg_joint]
  simp only [avg_const]
  ring

#print axioms sum_pinned
end Response.ERLower.Macro

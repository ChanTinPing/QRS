module

public import Response.SATGraph.Mask
public import Response.SATGraph.Ledger
@[expose] public section

/-!
# The repair bill with two different retention events

The exact exchangeable order belongs to the large experiment, conditioned
only on a symmetric fit test. The trial may subsequently require the
prefix *without* the last marked edges to be typical. Conditioning the
order on this second event before computing the marks' entropy would be
incorrect. Both exceptions are charged on explicitly coded observations.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Y I J Z T S : Type} [Fintype W] [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] [Fintype Z] [Fintype T] [Fintype S]
    [DecidableEq T] [DecidableEq S]

theorem ticket_independent (p : Probe.Law Z) (q : Probe.Law W) (f : W → X) :
    mix q (fun w => push p (fun z => (z,f w))) =
      joint p (fun _ => push q f) := by
  apply law_ext
  intro F
  simp only [avg_mix,avg_push,avg_joint]
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def penalty (n : ℕ) (c δ : ℝ) := δ * ((n:ℝ)*c) + n * exp (-c)

theorem conditioning_cost (p : Probe.Law W) (H : Query W) (A : W → Probe.Law X)
    (code : X → T → Bool) (hin : Function.Injective code) {c : ℝ} (hc : 0 ≤ c) :
    Profile.entropy (mix p A) ≤ Profile.entropy (mix (after p H) A) +
      penalty (Fintype.card T) c (1-prob p H) := by
  rw [penalty,← add_assoc]
  exact (ShortOrder.restrict (e := code) p H A hc).reflect.weaken hc hin

theorem repair_bound
    (q : Probe.Law W) (base : W → Y) (ord : W → J ↪ X)
    (hs : Listed q base ord) (e : I ↪ J) (p : Probe.Law Z)
    (H : Query W) (code : Z × Y × (I ↪ X) → T → Bool) (hin : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) {old b : ℝ} (ho : old ≤ Profile.entropy (push q base) + b) :
    Profile.entropy p + logMarks (Fintype.card J) (Fintype.card I) + old ≤
      Profile.entropy (joint p (fun _ => push (after q H) (Listed.ticket base ord e))) +
        (b + penalty (Fintype.card T) c (1-prob q H)) := by
  have h := conditioning_cost q H
    (fun w => push p (fun z => (z,Listed.ticket base ord e w))) code hin hc
  rw [ticket_independent,ticket_independent,mark_price hs] at h
  linarith

theorem repair_cost {U : Type} [Fintype U]
    (s : Probe.Law U) (F : Query U) (K : U → Probe.Law Y)
    (initial : Y → S → Bool) (inj : Function.Injective initial)
    (q : Probe.Law W) (base : W → Y) (ord : W → J ↪ X)
    (he : push q base = mix (after s F) K)
    (hs : Listed q base ord) (e : I ↪ J) (p : Probe.Law Z)
    (H : Query W) (code : Z × Y × (I ↪ X) → T → Bool) (hin : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    Profile.entropy p + logMarks (Fintype.card J) (Fintype.card I) +
      Profile.entropy (mix s K) ≤
      Profile.entropy (joint p (fun _ => push (after q H) (Listed.ticket base ord e))) +
      (penalty (Fintype.card S) c (1-prob s F) + penalty (Fintype.card T) c (1-prob q H)) := by
  exact repair_bound q base ord hs e p H code hin hc (by rw [he]; exact conditioning_cost s F K initial inj hc)

end Response.SATGraph

module

public import Response.SATGraph.Snapshot
@[expose] public section

/-!
# One offer, two consistent posterior projections

The new word and old word are independent before attachment. Both
posterior laws must be projections of the same conditional measure,
on every positive-mass outcome; zero-mass outcomes need no version.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Offer
variable {U W I : Type} [Fintype U] [Fintype W] [Fintype I]
    (p : Probe.Law U) (q : Probe.Law W) (K : U → W → Probe.Law I)

def law := mix (cross p q) (fun z => K z.1 z.2)

def afterOffer (i : I) := posterior (cross p q) (fun z => K z.1 z.2) i

def right (w : W) := mix p (fun u => K u w)

def left (u : U) := mix q (K u)

theorem right_mix : law p q K = mix q (right p K) := by
  apply law_ext
  intro f
  simp only [law,right,cross,avg_mix,avg_joint]
  rw [Probe.swap]

theorem left_mix : law p q K = mix p (left q K) := by
  apply law_ext
  intro f
  simp only [law,left,cross,avg_mix,avg_joint]

theorem raw (f : I → U → W → ℝ) :
    avg (law p q K) (fun i => avg (afterOffer p q K i) (fun z => f i z.1 z.2)) =
      avg p (fun u => avg q (fun w => avg (K u w) (fun i => f i u w))) := by
  unfold law afterOffer
  rw [reverse_mix,cross,avg_joint]

theorem left_post (i : I) (h : 0 < (law p q K).w i) :
    push (afterOffer p q K i) Prod.fst = posterior p (left q K) i := by
  apply law_ext
  intro f
  rw [avg_push]
  apply mul_left_cancel₀ h.ne'
  have r := posterior_avg (cross p q) (fun z => K z.1 z.2) i (fun z => f z.1)
  have a := posterior_avg p (left q K) i f
  refine r.trans ?_
  rw [cross,avg_joint,left_mix]
  refine Eq.trans ?_ a.symm
  apply congrArg (avg _)
  funext u
  simp only [left,mix,avg, mul_assoc, sum_mul]

theorem right_post (i : I) (h : 0 < (law p q K).w i) :
    push (afterOffer p q K i) Prod.snd = posterior q (right p K) i := by
  apply law_ext
  intro f
  rw [avg_push]
  apply mul_left_cancel₀ h.ne'
  have r := posterior_avg (cross p q) (fun z => K z.1 z.2) i (fun z => f z.2)
  have a := posterior_avg q (right p K) i f
  refine r.trans ?_
  rw [cross,avg_joint,right_mix,Probe.swap]
  refine Eq.trans ?_ a.symm
  apply congrArg (avg _)
  funext w
  simp only [right,mix,avg, mul_assoc, sum_mul]

end Offer

end Response.SATGraph

module

public import Response.SATGraph.Experiment
@[expose] public section

/-!
# Compare posteriors on different finite sample spaces

The embeddings refer to visible physical records, not random seeds.
All states within the same record must already be disintegrated.
Their private completions may have different descriptions; only the
law on a common hidden readout is carried through the comparison.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {I J X W : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype W]

structure Display (I X W : Type) [Fintype I] [Fintype X] [Fintype W] where
  law : Probe.Law I
  emit : I ↪ X
  answer : I → Probe.Law W

namespace Display
variable (P : Display I X W) (Q : Display J X W)

def record := push P.law P.emit

def decode (x : X) : Probe.Law W :=
  if h : ∃ i, P.emit i = x then P.answer h.choose else mix P.law P.answer

theorem decode_emit (i : I) : P.decode (P.emit i) = P.answer i := by
  have h : ∃ j, P.emit j = P.emit i := ⟨i,rfl⟩
  rw [decode,dite_eq_left h,P.emit.injective h.choose_spec]

def experiment : Experiment X W := ⟨P.record,P.decode⟩

def read (f : X → Probe.Law W → ℝ) := avg P.law fun i => f (P.emit i) (P.answer i)

def raw (g : X → W → ℝ) := avg P.law fun i => avg (P.answer i) (g (P.emit i))

theorem evaluate (f : X → Probe.Law W → ℝ) :
    P.experiment.evaluate f = P.read f := by
  simp only [Experiment.evaluate,experiment,record,avg_push,decode_emit,read]

theorem raw_eq (g : X × W → ℝ) :
    avg P.experiment.pair g = P.raw (fun x w => g (x,w)) := by
  rw [Experiment.pair,avg_joint]
  simp only [experiment,record,avg_push,decode_emit,raw]

def Compare (δ : ℝ) :=
  ∀ g : X → W → ℝ, (∀ x w, |g x w| ≤ 1) → |P.raw g - Q.raw g| ≤ δ

theorem transport {δ M L : ℝ} (h : P.Compare Q δ)
    {f : X → Probe.Law W → ℝ} (hb : ∀ x p, |f x p| ≤ M)
    (hl : ∀ x (p q : Probe.Law W), |f x p - f x q| ≤ L * ∑ a, |p.w a - q.w a|)
    (hm : 0 ≤ M) (hL : 0 ≤ L) :
    |P.read f - Q.read f| ≤ (M+2*L)*δ := by
  rw [← evaluate,← evaluate]
  refine Experiment.switch _ _ hb hl ?_ hm hL
  intro g hg
  rw [raw_eq,raw_eq]
  exact h _ (fun _ _ => hg _)

end Display

end Response.SATGraph

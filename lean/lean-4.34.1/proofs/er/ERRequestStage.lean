module

public import ERRequestGraph
public import ERPoolData
public import ERLateLimit
@[expose] public section

/-! The stage law takes exactly the same public and private samples
as the marked experiment, and reports only the set of old pairs. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]

def stageTag {n : ℕ} (t : Fin n → Tape l A k) (x : Slots (n*B l)) : A :=
  let u := ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool)) :
    Fin n × Slots (B l) ≃ Slots (n*B l)).symm x
  (t u.1 u.2).tag

def sampled (κ : Z l → Probe.Law (Tape l A k)) (μ : Probe.Law A)
    (rev : A → A) (h : ℕ) : Stages (Z l) (B l) h := fun n z =>
  SATGraph.mix (tensor (fun j => κ (z j))) (fun t =>
    SATGraph.mix (tags μ (n*B l-h)) (fun r => graphLaw h rev (stageTag t) r))

theorem sampled_avg (κ : Z l → Probe.Law (Tape l A k)) (μ : Probe.Law A)
    (rev : A → A) (h n : ℕ) (z : Fin n → Z l) (f : ObservedPairs (n*B l) h → ℝ) :
    avg (sampled κ μ rev h n z) f = avg (tensor (fun j => κ (z j))) (fun t =>
      avg (tags μ (n*B l-h)) (fun r =>
        avg (requestLaw h rev (stageTag t) r) (fun e => f (observedPairs h e)))) := by
  simp only [sampled,avg_mix,← project_request,avg_push]

variable {C : ℕ → Type} [∀ l, Fintype (C l)]
    (κ : ∀ l, Z l → Probe.Law (Tape l (C l) k)) (μ : ∀ l, Probe.Law (C l))
    (rev : ∀ l, C l → C l) (H : ℕ → ℕ → ℕ)

def requests (d : ℝ) (l i : ℕ) := tags (μ l) (M d l i - H l i)

def experiment (d : ℝ) := markedLaw (d:=d) κ (requests μ H d)
  (fun l i => requestLaw (H l i) (rev l))

theorem project_experiment (l i : ℕ) (z : I d l i → Z l) :
    push (experiment κ μ rev H d l i z) (observe (H l i)) =
      sampled (κ l) (μ l) (rev l) (H l i) (N d l i) z := by
  apply law_ext
  intro f
  rw [avg_push,experiment,markedLaw,avg_mix,draws_avg]
  simp only [Sheet.run,tapeSheet,avg_push]
  exact (sampled_avg (κ l) (μ l) (rev l) (H l i) (N d l i) z f).symm

#print axioms project_experiment
end Response.ERLower.Macro

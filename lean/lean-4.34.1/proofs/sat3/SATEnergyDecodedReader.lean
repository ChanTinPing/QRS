module

public import SATEnergyActualReader
@[expose] public section

/-!
# A physical exploration may remember invisible socket labels

The actual history retains the entire physical prefix; the ideal
replacement history retains only read marks. At time j compare the
next projected mark law conditional on the full actual prefix, not on
its image. This telescopes without lifting a law on marks back to a
law on physical socket names.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph

variable {X A M : Type} [Fintype X] [Fintype A] [Fintype M]
  (p : Probe.Law X) (physical : ℕ → X → A) (observe : ℕ → A → M)

def decodedTransition (j : ℕ) (a : A) : Probe.Law M :=
  Response.SATGraph.push (actualTransition p physical j a) (observe (j+1))

theorem decoded_actual_next (j : ℕ) (g : M → ℝ) :
    Probe.avg (actualState p physical (j+1)) (fun a => g (observe (j+1) a)) =
      Probe.avg (actualState p physical j)
        (fun a => Probe.avg (decodedTransition p physical observe j a) g) := by
  rw [actual_next_state]
  apply congrArg (Probe.avg (actualState p physical j))
  funext a
  rw [decodedTransition,Response.SATGraph.avg_push]

theorem actual_decoded_reader_compare (R : M → Probe.Law M) (f : M → ℝ)
    (h0 : ∀ m,0≤f m) (h1 : ∀ m,f m≤1)
    (budget : ℕ → A → ℝ)
    (step : ∀ j a (g : M → ℝ), (∀ m,0≤g m) → (∀ m,g m≤1) →
      |Probe.avg (decodedTransition p physical observe j a) g -
        Probe.avg (R (observe j a)) g| ≤ budget j a)
    (n j : ℕ) :
    |Probe.avg (actualState p physical (j+n)) (fun a => f (observe (j+n) a)) -
      Probe.avg (actualState p physical j) (fun a => replacementRun R f n (observe j a))| ≤
      ∑ i ∈ range n,Probe.avg (actualState p physical (j+i)) (budget (j+i)) := by
  induction n generalizing j with
  | zero => simp [replacementRun,runReader]
  | succ n ih =>
    let g := replacementRun R f n
    let a := Probe.avg (actualState p physical (j+(n+1))) (fun a => f (observe (j+(n+1)) a))
    let b := Probe.avg (actualState p physical (j+1)) (fun a => g (observe (j+1) a))
    let c := Probe.avg (actualState p physical j) (fun a => replacementRun R f (n+1) (observe j a))
    have hab : |a-b| ≤ ∑ i ∈ range n,Probe.avg (actualState p physical (j+1+i)) (budget (j+1+i)) := by
      have hj : j+(n+1)=j+1+n := by omega
      simpa only [a,b,g,hj] using ih (j+1)
    have hbc : |b-c| ≤ Probe.avg (actualState p physical j) (budget j) := by
      unfold b c
      rw [decoded_actual_next]
      change |Probe.avg (actualState p physical j) (fun a => Probe.avg (decodedTransition p physical observe j a) g) -
        Probe.avg (actualState p physical j) (fun a => Probe.avg (R (observe j a)) g)| ≤ _
      refine (avg_abs_diff _ _ _).trans (Probe.mono _ (fun a => ?_))
      exact step j a g (fun m => (replacementRun_range R f h0 h1 n m).1)
        (fun m => (replacementRun_range R f h0 h1 n m).2)
    change |a-c| ≤ _
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    have hh : (∑ i ∈ range n,Probe.avg (actualState p physical (j+(i+1))) (budget (j+(i+1)))) =
      ∑ i ∈ range n,Probe.avg (actualState p physical (j+1+i)) (budget (j+1+i)) := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [show j+(i+1)=j+1+i by omega]
    rw [hh]
    exact (abs_sub_le _ b _).trans (add_le_add hab hbc)

#print axioms decoded_actual_next
#print axioms actual_decoded_reader_compare
end Response.SATModel.EnergyBridge

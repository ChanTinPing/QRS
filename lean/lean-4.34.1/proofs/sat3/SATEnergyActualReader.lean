module

public import SATEnergyAdaptiveReveal
public import Response.SATGraph.Exceptional
@[expose] public section

/-!
# A graph run pays errors on its actual histories

An entire finite graph/word tape can be sampled first. The explorer's
states may then be deterministic functions of that same graph and all
previous answers. The next conditional law is the genuine posterior,
not a fresh graph. Comparing with a replacement kernel charges each
bounded-test error under the **actual** distribution of the history at
that step; unreachable or exceptional states need not have a good kernel.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph

variable {X S : Type} [Fintype X] [Fintype S] (p : Probe.Law X)
  (state : ℕ → X → S)

def actualState (j : ℕ) : Probe.Law S := Response.SATGraph.push p (state j)

def actualTransition (j : ℕ) (s : S) : Probe.Law S :=
  Response.SATGraph.push (Pins.after p (keep (fun x => state j x = s))) (state (j+1))

theorem actual_next_state (j : ℕ) (g : S → ℝ) :
    Probe.avg (actualState p state (j+1)) g =
      Probe.avg (actualState p state j) (fun s => Probe.avg (actualTransition p state j s) g) := by
  let K (x : X) : Probe.Law S := Response.SATGraph.push p (fun _ => state (j+1) x)
  have hx := Response.SATGraph.expose p (state j) K (fun z => g z.2)
  simp only [Response.SATGraph.avg_joint,Response.SATGraph.conditional,Response.SATGraph.avg_mix,
    K,Response.SATGraph.avg_push,Probe.avg_const] at hx
  simpa only [actualState,actualTransition,Response.SATGraph.avg_push,Function.comp_apply] using hx.symm

def replacementRun (R : S → Probe.Law S) (f : S → ℝ) (n : ℕ) (s : S) : ℝ :=
  runReader (fun _ : S => S) R (fun _ z => z) f n s

theorem replacementRun_range (R : S → Probe.Law S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (n : ℕ) (s : S) :
    0 ≤ replacementRun R f n s ∧ replacementRun R f n s ≤ 1 :=
  runReader_range _ R _ f h0 h1 n s

/-- A bounded replacement kernel comparison collected under the true
prefix history. No Markov hypothesis on the sampled physical object is
needed, and even the actual conditional kernel may be time dependent. -/
theorem actual_reader_compare (R : S → Probe.Law S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (budget : ℕ → S → ℝ)
    (step : ∀ j s (g : S → ℝ), (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      |Probe.avg (actualTransition p state j s) g - Probe.avg (R s) g| ≤ budget j s)
    (n j : ℕ) :
    |Probe.avg (actualState p state (j+n)) f -
      Probe.avg (actualState p state j) (replacementRun R f n)| ≤
      ∑ i ∈ Finset.range n, Probe.avg (actualState p state (j+i)) (budget (j+i)) := by
  induction n generalizing j with
  | zero =>
    change |Probe.avg (actualState p state j) f - Probe.avg (actualState p state j) f| ≤ 0
    simp
  | succ n ih =>
    let g := replacementRun R f n
    let a := Probe.avg (actualState p state (j+(n+1))) f
    let b := Probe.avg (actualState p state (j+1)) g
    let c := Probe.avg (actualState p state j) (replacementRun R f (n+1))
    have hab : |a-b| ≤ ∑ i ∈ Finset.range n,
        Probe.avg (actualState p state (j+1+i)) (budget (j+1+i)) := by
      have hj : j+(n+1) = j+1+n := by omega
      simpa only [a,b,g,hj] using ih (j+1)
    have hbc : |b-c| ≤ Probe.avg (actualState p state j) (budget j) := by
      unfold b c
      rw [actual_next_state]
      change |Probe.avg (actualState p state j) (fun s => Probe.avg (actualTransition p state j s) g) -
        Probe.avg (actualState p state j) (fun s => Probe.avg (R s) g)| ≤ _
      refine (avg_abs_diff _ _ _).trans (Probe.mono _ (fun s => ?_))
      exact step j s g (fun z => (replacementRun_range R f h0 h1 n z).1)
        (fun z => (replacementRun_range R f h0 h1 n z).2)
    change |a-c| ≤ _
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hh : (∑ i ∈ Finset.range n,
        Probe.avg (actualState p state (j+(i+1))) (budget (j+(i+1)))) =
        ∑ i ∈ Finset.range n, Probe.avg (actualState p state (j+1+i)) (budget (j+1+i)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show j+(i+1) = j+1+i by omega]
    rw [hh]
    exact (abs_sub_le _ b _).trans (add_le_add hab hbc)

theorem actual_reader_bad_prefix_budget (R : S → Probe.Law S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1)
    (good : ℕ → S → Prop) (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (step : ∀ j s, good j s → ∀ g : S → ℝ, (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      |Probe.avg (actualTransition p state j s) g - Probe.avg (R s) g| ≤ δ j)
    (n j : ℕ) :
    |Probe.avg (actualState p state (j+n)) f -
      Probe.avg (actualState p state j) (replacementRun R f n)| ≤
      ∑ i ∈ Finset.range n, (δ (j+i) +
        Probe.avg (actualState p state (j+i)) (fun s => if good (j+i) s then 0 else (1:ℝ))) := by
  let charge (j : ℕ) (s : S) := δ j + (if good j s then 0 else (1:ℝ))
  have hx : ∀ i s g, (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      |Probe.avg (actualTransition p state i s) g - Probe.avg (R s) g| ≤ charge i s := by
    intro i s g hg0 hg1
    by_cases h : good i s
    · simpa only [charge,h,ite_true,add_zero] using step i s h g hg0 hg1
    · simp only [charge,h,ite_false]
      have le1 (μ : Probe.Law S) : Probe.avg μ g ≤ 1 :=
        (Probe.mono μ (g := fun _ => 1) hg1).trans_eq (Probe.avg_const μ _)
      refine le_trans (abs_le.mpr ⟨?_,?_⟩ : _ ≤ (1:ℝ)) (le_add_of_nonneg_left (hδ i))
      · linarith [Probe.nonneg (actualTransition p state i s) hg0, le1 (R s)]
      · linarith [le1 (actualTransition p state i s), Probe.nonneg (R s) hg0]
  simpa only [charge,Probe.add,Probe.avg_const] using actual_reader_compare p state R f h0 h1 charge hx n j

#print axioms actual_next_state
#print axioms actual_reader_compare
#print axioms actual_reader_bad_prefix_budget
end Response.SATModel.EnergyBridge

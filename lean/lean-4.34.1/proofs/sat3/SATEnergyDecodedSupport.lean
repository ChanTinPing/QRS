module

public import SATEnergyDecodedReader
public import Response.SATGraph.PublicFibre
@[expose] public section

/-!
# Only realized decoded histories need a correct replacement step

For an encoded adaptive matching, most elements of the formal state
alphabet are not genuine histories. Null physical fibres contribute
nothing, so the bounded comparison needs its one-step proof only at
actual samples of positive weight.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {X A M : Type} [Fintype X] [Fintype A] [Fintype M]
  (p : Probe.Law X) (physical : ℕ → X → A) (observe : ℕ → A → M)

theorem actual_decoded_reader_from_samples (R : M → Probe.Law M) (f : M → ℝ)
    (h0 : ∀ m,0≤f m) (h1 : ∀ m,f m≤1) (budget : ℕ → A → ℝ)
    (step : ∀ j x, 0<p.w x → ∀ g : M → ℝ, (∀ m,0≤g m) → (∀ m,g m≤1) →
      |Probe.avg (decodedTransition p physical observe j (physical j x)) g -
        Probe.avg (R (observe j (physical j x))) g| ≤ budget j (physical j x))
    (n j : ℕ) :
    |Probe.avg (actualState p physical (j+n)) (fun a => f (observe (j+n) a)) -
      Probe.avg (actualState p physical j) (fun a => replacementRun R f n (observe j a))| ≤
      ∑ i ∈ range n,Probe.avg (actualState p physical (j+i)) (budget (j+i)) := by
  let B (k : ℕ) (a : A) := if 0<(actualState p physical k).w a then budget k a else 1
  have hB (k : ℕ) (a : A) (g : M → ℝ) (hg0 : ∀ m,0≤g m) (hg1 : ∀ m,g m≤1) :
      |Probe.avg (decodedTransition p physical observe k a) g -
        Probe.avg (R (observe k a)) g| ≤ B k a := by
    by_cases ha : 0<(actualState p physical k).w a
    · obtain ⟨x,hx,he⟩ := Response.SATGraph.push_support (q := p) (f := physical k) ha
      rw [← he]
      have hh : 0<(actualState p physical k).w (physical k x) := by rwa [he]
      simpa only [B,ite_eq_left hh] using step k x hx g hg0 hg1
    · simp only [B,ite_eq_right ha]
      have H (q : Probe.Law M) : Probe.avg q g ≤ 1 :=
        (Probe.mono q (g := fun _ => 1) hg1).trans_eq (Probe.avg_const q _)
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith [Probe.nonneg (decodedTransition p physical observe k a) hg0, H (R (observe k a))]
      · linarith [H (decodedTransition p physical observe k a), Probe.nonneg (R (observe k a)) hg0]
  have he (k : ℕ) : Probe.avg (actualState p physical k) (B k) =
      Probe.avg (actualState p physical k) (budget k) := by
    unfold Probe.avg
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0<(actualState p physical k).w a
    · simp only [B,ite_eq_left h]
    · have hzero := (le_of_not_gt h).antisymm ((actualState p physical k).nonneg a)
      rw [hzero,zero_mul,zero_mul]
  simpa only [he] using actual_decoded_reader_compare p physical observe R f h0 h1 B hB n j

#print axioms actual_decoded_reader_from_samples
end Response.SATModel.EnergyBridge

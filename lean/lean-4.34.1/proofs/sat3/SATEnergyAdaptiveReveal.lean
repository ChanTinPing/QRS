module

public import SATEnergyColourReveal
@[expose] public section

/-!
# Adaptive reservoir loss for a bounded local reader

The next colour and the excluded set both depend on the actual observed
history. The calculation compares their conditional transition laws
*at the same history*, never inferring independence after a reveal.
This is the finite error ledger for a bounded exploration of the typed
graph; relating its transitions to a particular planted sampler and
controlling the hole/collision guards remain separate.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER

variable {S : Type} (J : S → Type) [∀ s, Fintype (J s)]

def runReader (K : ∀ s, Probe.Law (J s)) (next : ∀ s, J s → S) (f : S → ℝ) :
    ℕ → S → ℝ
  | 0, s => f s
  | n+1, s => Probe.avg (K s) fun j => runReader K next f n (next s j)

theorem runReader_range (K : ∀ s, Probe.Law (J s)) (next : ∀ s, J s → S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (n : ℕ) (s : S) :
    0 ≤ runReader J K next f n s ∧ runReader J K next f n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact ⟨h0 _,h1 _⟩
  | succ n ih =>
    unfold runReader
    exact ⟨Probe.nonneg _ (fun j => (ih (next s j)).1),
      (Probe.mono _ (g := fun _ => 1) (fun j => (ih (next s j)).2)).trans_eq (Probe.avg_const _ _)⟩

theorem avg_abs_diff {X : Type} [Fintype X] (μ : Probe.Law X) (f g : X → ℝ) :
    |Probe.avg μ f - Probe.avg μ g| ≤ Probe.avg μ (fun x => |f x - g x|) := by
  unfold Probe.avg
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ x, |μ.w x * (f x - g x)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp_rw [abs_mul,abs_of_nonneg (μ.nonneg _)]

/-- Per-step budgets may be arbitrary deterministic envelopes indexed by
remaining depth. The next state itself is fully adaptive. -/
theorem runReader_compare (K R : ∀ s, Probe.Law (J s)) (next : ∀ s, J s → S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (δ : ℕ → ℝ)
    (hone : ∀ t s (g : J s → ℝ), (∀ j, 0 ≤ g j) → (∀ j, g j ≤ 1) →
      |Probe.avg (K s) g - Probe.avg (R s) g| ≤ δ t) (n : ℕ) (s : S) :
    |runReader J K next f n s - runReader J R next f n s| ≤ ∑ t ∈ Finset.range n, δ t := by
  induction n generalizing s with
  | zero => simp [runReader]
  | succ n ih =>
    let g (j : J s) := runReader J R next f n (next s j)
    let h (j : J s) := runReader J K next f n (next s j)
    have hh : |Probe.avg (K s) h - Probe.avg (K s) g| ≤ ∑ t ∈ Finset.range n, δ t :=
      (avg_abs_diff (K s) h g).trans ((Probe.mono _ (g := fun _ => _) (fun j => ih (next s j))).trans_eq
        (Probe.avg_const _ _))
    have h₂ := hone n s g (fun j => (runReader_range J R next f h0 h1 _ _).1)
      (fun j => (runReader_range J R next f h0 h1 _ _).2)
    change |Probe.avg (K s) h - Probe.avg (R s) g| ≤ _
    rw [Finset.sum_range_succ]
    calc
      _ = |(Probe.avg (K s) h - Probe.avg (K s) g) + (Probe.avg (K s) g - Probe.avg (R s) g)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh h₂)

variable [∀ s, Nonempty (J s)]

def liveDraw (removed : ∀ s, Finset (J s)) [∀ s, Nonempty (Remaining (removed s))]
    (s : S) : Probe.Law (J s) :=
  Response.SATGraph.push (Probe.uniform (Remaining (removed s))) Subtype.val

/-- At every live prefix, the loss is the actual used-socket fraction in
that prefix's colour class. If all such fractions are ≤ ε, an arbitrary
bounded reader of the explored history costs at most nε. -/
theorem runReader_removal (removed : ∀ s, Finset (J s)) [∀ s, Nonempty (Remaining (removed s))]
    (next : ∀ s, J s → S) (f : S → ℝ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) {ε : ℝ}
    (hε : ∀ s, ((removed s).card : ℝ) / Fintype.card (J s) ≤ ε) (n : ℕ) (s : S) :
    |runReader J (liveDraw J removed) next f n s -
      runReader J (fun i => Probe.uniform (J i)) next f n s| ≤ (n:ℝ)*ε := by
  have h := runReader_compare J (liveDraw J removed) (fun i => Probe.uniform (J i))
    next f h0 h1 (fun _ => ε) (fun _ i g hg hg' => by
      rw [liveDraw,Response.SATGraph.avg_push]
      exact (uniform_removed_gap (removed i) g hg hg').trans (hε i)) n s
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h

#print axioms runReader_range
#print axioms avg_abs_diff
#print axioms runReader_compare
#print axioms runReader_removal
end Response.SATModel.EnergyBridge

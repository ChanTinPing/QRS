module

public import Response.SATGraph.PowerChoose
public import Response.SATGraph.PowerBound
@[expose] public section

/-!
# Asymptotic relative entropy of the observable finite graph

No limiting observation or convergence assumption occurs in this
bound. The ordinary null law is the uniform partial matching at
the prescribed number of holes. All hidden blocks and public tags
retain their original distribution.
-/

-- Allow the fixed finite powers without Lean 4.37.1's exponent warning.
set_option exponentiation.threshold 512

open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

open Powers
namespace Slate.Garden
open Bipartite

variable {A X D : Type} [Fintype A] [Fintype X] [Fintype D] {b : ℕ} [NeZero b]

theorem samples_fit (t : ℕ) : t^300 ≤ t^400*b := by
  rcases Nat.eq_zero_or_pos t with rfl|hp
  · exact (zero_pow (by decide : 300 ≠ 0) : (0:ℕ)^300 = 0).le.trans (Nat.zero_le _)
  exact (Nat.pow_le_pow_right hp (by decide : 300 ≤ 400)).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos b))

theorem sample_graph (t : ℕ) : Nonempty (OpenGraph (Slot (t^400) b) (t^300)) := by
  apply Fintype.card_pos_iff.mp
  rw [graph_count]
  apply Nat.mul_pos
  · unfold Slot
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.choose_pos (samples_fit t)
  · exact Nat.descFactorial_pos.mpr (Nat.sub_le ..)

variable (M : Garden A X D b) [Nonempty A]

def sampleGraph (t : ℕ) :=
  let _ : Nonempty (OpenGraph (Slot (t^400) b) (t^300)) := sample_graph t
  M.graphLaw (t^400) (t^400*b-t^300) (t^300)

def sampleCost (t : ℕ) :=
  avg (M.publicLaw (t^400)) (fun x => flatCost (M.sampleGraph t x)) / ↑(t^400:ℕ)

def FixedBound (B : ℝ) :=
  ∀ v, ReportLaw.Bary M.p v → M.Fixed v → M.weakScore v ≤ B

theorem ordinary_strict {B : ℝ} (hB : 0 ≤ B) (below : M.ScoreBelow B) :
    ∀ᶠ t : ℕ in atTop, M.sampleCost t ≤ B+(t:ℝ)⁻¹ := by
  obtain ⟨k,hk⟩ := Window.public_bound hB below
  filter_upwards [Window.ample M,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop k)]
      with t h hk'
  unfold Window.Natural at h
  have : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) h.big⟩
  have : NeZero (t^400) := ⟨h.big_graph.ne'⟩
  have : NeZero (t^300+b) := ⟨(Nat.add_pos_right _ (NeZero.pos b)).ne'⟩
  have : Nonempty (OpenGraph (Slot (t^400) b) (t^300)) := sample_graph t
  exact hk h hk'

theorem ordinary_fixed {B : ℝ} (hB : 0 ≤ B) (below : M.FixedBound B)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, M.sampleCost t ≤ B+δ := by
  have he : M.ScoreBelow (B+δ/2) :=
    fun v hv h => (below v hv h).trans_lt (lt_add_of_pos_right B (half_pos hd))
  have ht := M.ordinary_strict (add_nonneg hB (half_pos hd).le) he
  have hv := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds (half_pos hd))
  filter_upwards [ht,hv] with t h hi
  exact h.trans (by change (t:ℝ)⁻¹ < δ/2 at hi; linarith)


end Slate.Garden
end Response.SATGraph

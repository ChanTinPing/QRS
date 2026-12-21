module

public import ZigzagRepairNextHighFund
@[expose] public section

/-! The high-phase menu succeeds on the observed fibre with arbitrarily
small error, including the cost of repairing the resampled graph. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

variable {u B X : ℕ → ℕ} {δ d ζ v ε : ℝ}

theorem high_success (h : Peak u B δ) (lo : 1/2 < δ) (hi : δ < 1)
    (_hd : δ < d) (hd' : d < 1) (hv : 1/8 < v) (hv' : 1-δ < 2*v)
    (hv'' : 2*v < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ Distance.exceptional (u i) (B i) →
      G ∉ damageTailExceptional u B (fun i V => (u i:ℝ) - (u i:ℝ)^((d+1)/2) ≤ V.card)
        (v/2) v i →
      (count (B i) G:ℝ) ≤ (u i:ℝ)^d →
      ∀ K : ℕ, narrow (u i) (B i) K → ∀ q, (batch G (B i) 0 q).Nonempty →
        HighPrepared G (B i) K q ((u i:ℝ)^v) →
        (((fibre (seen G (B i))).filter (fun H => K+⌊(u i:ℝ)^v⌋₊ < chi H)).card:ℝ) ≤
          (fibre (seen G (B i))).card * ε := by
  let ε₀ := ε/32
  have ep' : 0 < ε₀ := by unfold ε₀; positivity
  let e := (d+1)/2
  have lt : e < 1 := by unfold e; linarith
  obtain ⟨ζ,hζ,hvζ⟩ := exists_between (show (1-δ)/2 < v by linarith)
  have base := OrderAt.base h.large
  have small := ((base.power d).mul h.small).smaller (base.power e) h.large
    (by unfold e; linarith)
  have tiny := (base.power (v/2-v)).zero h.large (by linarith)
  filter_upwards [small,tiny.eventually (gt_mem_nhds ep'),
    Witness.low_setup h (by linarith) hv (by linarith) hvζ ep',
    Witness.low_setup h (by linarith) (by norm_num : (1/8:ℝ)<0.75) (by norm_num)
      (show ζ < 0.75 by linarith) ep',
    high_uniform h lo hi lt (show 1-δ < 2*ζ by linarith) (show v < 1/2 by linarith) ep']
    with i size sm hs ht hu G hg gt hc K hk q hh hp
  have loss := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (B i))).trans size.le
  have pay := high_fund hs ht hu hg loss hk hh hp
  have hb := hk.1.size
  have tail := tailBound_good gt
  have cost := Budget.bound (by omega : 2 ≤ B i) pay
    (Nat.lt_floor_add_one ((u i:ℝ)^v)).le tail
  refine cost.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have drop := hs.ready.loss
  change (u i:ℝ)^(v/2-v) < ε₀ at sm
  unfold ε₀ at *
  linarith only [drop,sm,ep]

#print axioms high_success
end Response.Zigzag.Replica.Profile
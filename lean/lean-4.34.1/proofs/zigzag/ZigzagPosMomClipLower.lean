module

public import ZigzagPosMomClip
@[expose] public section

/-! Uniform gated first moment with both truncations incorporated. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

set_option maxHeartbeats 1100000 in
theorem clip_lower {x b k : ℕ → ℕ} {δ ε κ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) (kp : 0 < κ) :
    ∀ᶠ i in atTop, ∀ {r z : ℝ} {P : Finset (Block (x i))} {f : ℕ},
      Choice (x i) (b i) (k i) (fBound (x i) (b i)) r ε → z ≤ r →
      Shape P (b i) (k i) → (internal P).card = f →
      (tail (x i) (b i) r-4*ε)*highGraphSingleBenchmark (x i) (k i) (b i) f ≤
        finiteMean (clip (b i) (k i) f P z κ r) := by
  have sq := square_window h hk lo hi (show 0 < κ/2 by positivity)
  have grow := ((OrderAt.fixed h.large (show 0 < κ/2 by positivity)).mul
    (scale_order h hk)).grows h.large (by linarith)
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  filter_upwards [peak_geometry h,hk.pos,h.amount.pos,β,sq,select_window h hk lo hi ep,
    grow.eventually (eventually_ge_atTop (-log ε))] with i geo kpos mp βs square low big r z P f c zr p pf
  have hb : 3 ≤ b i := by omega
  have bp : 0 < b i := by omega
  have hx : 2 ≤ x i := by omega
  let B := highGraphSingleBenchmark (x i) (k i) (b i) f
  let S := topPoissonMean (x i) (k i) (b i)
  let D := scale (x i) (b i) (k i)
  let w := mix (b i) (k i) P (rawTilt (x i) f)
  let τ := tail (x i) (b i) r
  let A := clip (b i) (k i) f P z κ r
  let H := exp (S/2-κ*D)
  have nn : 0 ≤ B := by unfold B highGraphSingleBenchmark;positivity [sub_pos.mpr βs]
  have ta : τ ≤ 1 := by unfold τ;rw [← plain_ev _ hb];exact (law_tail_bounds ..).2
  by_cases u : τ ≤ 4*ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) nn).trans
      (div_nonneg (sum_nonneg fun G _ => (clip_bounds bp _ _ _ _ _ _ G).1) (by positivity))
  have pos : 0 ≤ τ-ε := by linarith
  have lm : (1-2*ε)*B ≤ finiteMean w := by
    refine le_trans ?_ (low p pf)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-ε))
        (by linarith only [u,ta] : 0 ≤ 1-ε),sq_nonneg ε]) nn
  have gate := (mul_le_mul_of_nonneg_left lm pos).trans
    (mix_lower bp c p (rawTilt_bound hx p pf))
  have d : finiteMean (gated (b i) r w) ≤ finiteMean A+
      H*finiteMean (fun G => (w G)^2*undo (b i) (k i) G) := by
    unfold finiteMean
    rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    exact fun G _ => clip_loss bp (by exact_mod_cast kpos) geo.2.2.1.le mp f P zr κ G
  have rem : H*exp (-S/2+κ/2*D) ≤ ε := by
    unfold H
    rw [← exp_add]
    apply (Real.le_log_iff_exp_le ep).mp
    change -log ε ≤ κ/2*D at big
    linarith only [big]
  have cost := mul_le_mul_of_nonneg_left (square p pf) (show 0 ≤ H from (exp_pos _).le)
  rw [← mul_assoc H] at cost
  have loss := cost.trans (mul_le_mul_of_nonneg_right rem nn)
  have small : τ-4*ε+ε ≤ (τ-ε)*(1-2*ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left ta ep.le,sq_nonneg ε]
  change (τ-4*ε)*B ≤ finiteMean A
  linarith only [gate,d,loss,mul_le_mul_of_nonneg_right small nn]

#print axioms clip_lower
end CountGate

end Response.Zigzag.Replica.FibreRepair

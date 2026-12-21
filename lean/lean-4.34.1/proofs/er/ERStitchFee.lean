module

public import ERStitchPacket
@[expose] public section

/-! The two exceptional probabilities cost a vanishing amount uniformly
over the chosen row and depth. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

theorem stitch_fee_le (A : Type) [Fintype A] (l n m t : ℕ) {r c : ℝ} (hc : 0 ≤ c)
    (size : B l < m) :
    stitchFee l n m t A r c ≤
      2 * (1+(B l:ℝ)) * (exposure A l n m r * (Fintype.card (Digits l A n t)*c) +
        Fintype.card (Digits l A n t) * exp (-c)) := by
  have cmp := exposure_mono A l n (Nat.sub_pos_of_lt size) (Nat.sub_le _ _) r
  have pos : 0 ≤ exposure A l n m r := by unfold exposure SATGraph.risk; positivity
  have bits : (Fintype.card (MarkBits l A n t):ℝ) ≤
      (1+(B l:ℝ))*Fintype.card (Digits l A n t) := by exact_mod_cast record_count l n t A
  let x := exposure A l n m r
  let y := (1+(B l:ℝ))*Fintype.card (Digits l A n t)
  unfold stitchFee
  refine le_trans (b:=(x+x)*(y*c)+y*exp (-c)) ?_ ?_
  · unfold x y
    gcongr
  have nn : 0 ≤ y * exp (-c) := by unfold y; positivity
  unfold x y
  unfold y at nn
  linarith only [nn]

theorem stitch_vanish {d : ℝ} (hd : 0 < d) (l : ℕ) (A : Type) [Fintype A] {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
      ∀ t ∈ range (depths i), stitchFee l n (n*B l-hiddenPairs l i) t A (radius i) (speed i) ≤ ε := by
  have tend := (guardAllowance_zero A).const_mul (2*(1+(B l:ℝ)))
  rw [mul_zero] at tend
  filter_upwards [tend.eventually (gt_mem_nhds he),fee_small hd l A] with i hi fee
  intro n lo top t ht
  have size := suffix_size lo
  have sub : hiddenPairs l i < n*B l := by omega
  exact (stitch_fee_le A l n _ t (speed_pos i).le size).trans
    ((mul_le_mul_of_nonneg_left (fee n t top.le (mem_range.mp ht) sub) (by positivity)).trans hi.le)

end Response.ERLower.Macro

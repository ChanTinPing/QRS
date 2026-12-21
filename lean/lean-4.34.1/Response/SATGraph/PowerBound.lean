module

public import Response.SATGraph.PowerEnds
public import Response.SATGraph.PowerFees
@[expose] public section

/-! One finite deterministic residual in the ordinary graph bound. -/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite


private theorem settle_prices {v a e g k r N T S B : ℝ} (hv : 0 < v) (hT : 0 < T)
    (hN : 0 < N) (hS : S ≤ N) (hB : 0 ≤ B)
    (bill : v*(T*a) ≤ v*(S*(T*B)) + e + g + v*k)
    (total : e + g + v*k ≤ v*T*N*r) :
    a/N ≤ B+r := by
  rw [div_le_iff₀ hN]
  refine le_of_mul_le_mul_left ?_ hv
  refine le_of_mul_le_mul_left ?_ hT
  rw [mul_left_comm T v a,mul_left_comm T v]
  refine bill.trans ?_
  rw [add_assoc (v*_+_),add_assoc (v*_),← add_assoc e]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS
    (mul_nonneg hT.le hB)) hv.le) total).trans_eq ?_
  ring


variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W

theorem leftovers {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ R) :
    κ * (↑(N-z:ℕ) * ceiling A z N b h T d q ε ε ε R ρ θ) +
      ↑(N-z:ℕ) * fine A N b h T ε K ε R ρ θ +
      4*ε^3 * ((∑ i ∈ Ico z N, fees W.road T i) + M.ends N h z T R)
        ≤ 4*ε^3*T*N*R⁻¹ := by
  have first := ((base_hi R).relax hk hk').mul (W.duration.mul W.ceiling_hi)
  have second := W.duration.mul W.fine_hi
  have third := W.price_weight.mul (W.full_fees.add W.end_cost)
  have low := ((W.price_floor.mul W.pins.lo).mul W.main.lo).mul (power_lo R (-1))
  rw [zpow_neg_one] at low
  exact ((first.add second).add third).le low (by decide)

omit W large in
theorem public_bound [Nonempty A] {B : ℝ} (hB : 0 ≤ B) (below : M.ScoreBelow B) :
    ∃ k : ℝ, ∀ {R : ℝ} [Fact (2 ≤ R)] {N z h T : ℕ} [NeZero N] [NeZero (h+b)]
      [Nonempty (OpenGraph (Slot N b) h)] {d ε ρ θ q K : ℝ},
      Window M R N z h T d ε ρ θ q K → k ≤ R →
      avg (M.publicLaw N) (fun x => flatCost (M.graphLaw N (N*b-h) h x)) / N ≤
        B+R⁻¹ := by
  obtain ⟨k,hk,hbill⟩ := M.channel_bound below
  refine ⟨k,?_⟩
  intro r _ N' z' h' T' _ _ _ d' ε' ρ' θ' q' K' w hkr
  have hc := (Nat.le_add_right h' b).trans (w.free w.warm)
  exact settle_prices w.price_floor.pos w.pins.lo.pos w.main.lo.pos
    (Nat.cast_le.mpr (Nat.sub_le ..)) hB
    (hbill w.road w.license w.runway w.short hc (r0 r).le)
    (w.leftovers hk hkr)

end Window
end Slate.Garden
end Response.SATGraph

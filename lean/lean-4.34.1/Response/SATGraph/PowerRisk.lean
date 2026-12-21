module

public import Response.SATGraph.PowerWindow
@[expose] public section

/-! A single allowance for every inventory shortage. -/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W


omit [NeZero b] in
theorem risk_small {B : ℝ} (hn : 0 < n) (hu : Hi R n 401)
    (hb : 0 < B) (hv : Hi R B 1) :
    Hi R (risk n B d) (-1000) := by
  have he : Lo R (2*d^2) 410 := by
    refine (W.width.lo.mul W.width.lo).relax ?_
    rw [← sq]; linarith [sq_nonneg d]
  refine W.thin.relax (Real.exp_pos _).le ?_
  rw [risk,Real.exp_le_exp,neg_div,neg_le_neg_iff]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)*B^2)).mpr
    (((base_hi R).mul (hu.mul (hv.pow 2))).le he (by decide))

theorem triple (hn : 0 < n) (hu : n ≤ N*b) :
    Hi R (tripleRisk (Fintype.card A) N b n d) (-996) := by
  have hh := W.risk_small W.big_graph (W.main.hi.raise (by decide))
    (Nat.cast_pos.mpr (NeZero.pos b)) W.length
  have ht := W.risk_small hn ((W.graph_hi le_rfl).relax (by positivity) (Nat.cast_le.mpr hu))
    zero_lt_one ((uni R).raise (by decide))
  let u := W.alphabet.mul (W.two.mul hh)
  let v := W.alphabet.mul (W.two.mul ht)
  exact (u.add u).add v

theorem short_pay : Hi R (shortage A N b d) (-996) :=
  W.triple (Nat.mul_pos W.big_graph (NeZero.pos b)) le_rfl

theorem rare : shortage A N b d < 1 := by
  have ho : Lo R 1 0 := ⟨(zpow_zero _).le⟩
  exact W.short_pay.lt ho (by decide)

theorem terminal :
    Hi R (M.reject N (N*b-h)) (-996) := by
  have hc : h ≤ N*b := (Nat.le_add_right h b).trans (W.free W.warm)
  have hk : 0 < N*b-h :=
    (W.stock_pos W.warm).trans_le (Nat.sub_le_sub_left (Nat.le_add_right h b) _)
  have gap (a : A) : 2*d ≤ ((↑(N*b:ℕ):ℝ)-↑(N*b-h:ℕ))*M.p.w a := by
    rw [Nat.cast_sub hc,sub_sub_cancel]
    exact (W.two.mul W.width.hi).le (W.holes.lo.mul (W.coin a)) (by decide)
  refine (W.triple hk (Nat.sub_le ..)).relax ?_
    (M.reject_bound W.big_graph hk W.width.hi.nn gap)
  unfold reject
  rw [bad_avg]
  exact Probe.nonneg _ fun _ => by split <;> norm_num

end Window
end Slate.Garden
end Response.SATGraph

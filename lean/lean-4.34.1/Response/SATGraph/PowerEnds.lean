module

public import Response.SATGraph.PowerCount
@[expose] public section

/-! The opening term, the terminal transcript and the optional
decoder failure live on different alphabets. No exponential
description of a single visible word is inserted in the estimate. -/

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
theorem log_cap {v : ℕ} (hx : Hi R v 500) :
    Hi R (log v) 3 := by
  have hp := r0 R
  refine ⟨Real.log_natCast_nonneg _,?_⟩
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simpa only [Nat.cast_zero,Real.log_zero] using (zpow_pos hp (3:ℤ)).le
  refine (Real.log_le_log (Nat.cast_pos.mpr hv) hx.bound).trans ?_
  rw [Real.log_zpow]
  have hl : Hi R (log R) 1 :=
    (base_hi R).relax (Real.log_nonneg (r1 R).le)
      ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one))
  have hc : Hi R ((500:ℤ):ℝ) 2 := by
    refine ⟨by norm_num,?_⟩
    norm_num
    nlinarith [W.big]
  exact (hc.mul hl).bound

omit [NeZero b] in
theorem transcript (ht : t < T) :
    Hi R (log (Fintype.card
      (Response.SATGraph.Window.Transcript (Addr (Fin N) A b) t))) 273 := by
  have hu : Hi R (Fintype.card (Addr (Fin N) A b × Bool)) 500 := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact (W.addr.mul W.two).raise (by decide)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
  exact (W.pin_count ht).mul (W.log_cap hu)

theorem last_price (ht : t < T) : Hi R (M.escape (Fin N) N (N*b-h) t R) 274 := by
  unfold escape
  rw [Fintype.card_sum]
  exact (W.transcript ht).add
    (W.exceptional ((W.words le_rfl ht).raise (by decide)) W.terminal)

omit [NeZero b] in
theorem opening_words :
    Hi R (log (Fintype.card (Fin z → D))) 353 := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
  exact W.start.hi.mul (W.log_cap (W.labels.raise (by decide)))

theorem opening_graph :
    Hi R (logVolume (z*b-h) h) 355 := by
  have hc : Hi R (↑(z*b-h+h:ℕ):ℝ) 351 := by
    have ht := W.start.hi.mul W.length
    rw [← Nat.cast_mul] at ht
    exact ht.relax (by positivity)
      (Nat.cast_le.mpr (Nat.sub_add_cancel ((Nat.le_add_right h b).trans (W.free le_rfl))).le)
  have hlf : Hi R (lf (z*b-h+h)) 354 := by
    refine (hc.mul (W.log_cap (hc.raise (by decide)))).relax (Real.log_natCast_nonneg _) ?_
    simpa only [Nat.zero_add,lf,Nat.factorial_zero,Nat.cast_one,Real.log_one,sub_zero]
      using factorial_upper 0 (z*b-h+h)
  refine (W.two.mul hlf).relax ?_ ?_
  · rw [← graph_entropy (Fin (z*b-h+h)) (Fintype.card_fin _)]
    exact Real.log_natCast_nonneg _
  · exact (sub_le_self _ (Real.log_natCast_nonneg _)).trans
      (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)))

theorem end_cost : Hi R (M.ends N h z T R) 627 := by
  have ht : Hi R (↑(range T).card:ℝ) 270 := by rw [card_range]; exact W.pins.hi
  exact (W.pins.hi.mul (W.opening_graph.add W.opening_words)).add
    (sum_power ht fun _ hi => W.last_price (mem_range.mp hi))

end Window
end Slate.Garden
end Response.SATGraph

module

public import Response.Regular.SelfDescend
public import Response.Regular.SelfLabel
@[expose] public section

open Finset Response.ER.Warning.Net
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def squares (f : V → V) := ∑ x, ((block f x).card:ℝ)

include D in
theorem susceptibility {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R U w)
    (L : ℕ) (many : 4*L ≤ U.card) :
    (∑ ω ∈ t, squares (label src R U (r ω))) ≤
      ((Fintype.card V:ℝ) + (∑ i ∈ U, w i)*cap (Fintype.card V) L) * t.card := by
  let c := cap (Fintype.card V) L
  have nc : 0 ≤ c := by unfold c cap; positivity
  have e := D.descend src R pos light (Subset.rfl) L (by omega)
  have b (x) := D.region_mean src R (Subset.rfl) (z:=fun i => w i*c)
    (fun i => mul_nonneg (zero_le_one.trans (pos i)) nc) e x
  unfold squares
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ =>
    (sum_le_sum fun ω _ => Nat.cast_le.mpr (card_le_card (label_sub src R U (r ω) x))).trans (b x)) ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one]
  simp only [sockets,sum_filter]
  rw [sum_comm (t:=U)]
  simp [c,sum_mul]

theorem cap_bound {M N : ℕ} {B : ℝ} (pos : 0 < B) (lo : N*B ≤ (M:ℝ)) :
    cap N (M/4) ≤ 2+4/B := by
  have t : (M:ℝ) ≤ 4*((M/4:ℕ)+1:ℝ) := by
    exact_mod_cast (show M ≤ 4*(M/4+1) by omega)
  have e : ((M/4:ℕ)+1:ℝ) ≤ 2^(M/4) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=M/4))
  rw [cap,one_div,inv_pow,← div_eq_mul_inv]
  refine add_le_add le_rfl ((div_le_div_iff₀ (by positivity) pos).mpr ?_)
  linarith only [lo,t,e]

include D in
theorem block_tail {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R U w)
    {B A : ℝ} (hp : 0 < B) (floor : Fintype.card V*B ≤ (U.card:ℝ))
    (top : (∑ i ∈ U, w i) ≤ Fintype.card V * A)
    {s : ℝ} (hs : 0 < s) :
    (((t.filter fun ω => s < squares (label src R U (r ω))).card:ℝ)) ≤
      ((Fintype.card V + (Fintype.card V:ℝ)*A*(2+4/B))/s) * t.card := by
  let L := U.card/4
  have nn := sum_nonneg (s:=U) (fun i _ => zero_le_one.trans (pos i))
  have a := (D.susceptibility src R pos light L (by unfold L; omega)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul top (cap_bound hp floor) (by unfold cap; positivity) (nn.trans top)))
      (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ a
  refine le_trans (sum_le_sum fun ω hw => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => Nat.cast_nonneg _))
  exact (mem_filter.mp hw).2.le

end Response.Regular.SelfClass

module

public import Response.Zigzag.Slope
public import Response.Zigzag.Mix
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b m : ℕ} {K L : ℝ}

theorem fixed_cmp (hk : narrow n b K) (hl : narrow n b L)
    (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (T : Finset (Label n b)) (U : Finset (Label n (b+1))) :
    fixed K m U T ≤ exp (|K-L| * slope n b) * fixed L m U T := by
  unfold fixed
  split
  · rename_i ha
    have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 20 ha.2.2.2.1)).trans hm
    let x := remnant n b U.card
    have hx : n ≤ 2*x := by
      unfold x remnant
      apply le_trans (b := 2*(n - U.card*(b+1))) _ le_rfl
      rw [Nat.mul_sub]
      apply Nat.le_sub_of_add_le
      nlinarith
    have hb := hk.1.size
    have h4 : 4*b ≤ x := by omega
    have hs : slope x b ≤ slope n b := by
      have h0 : 0 < x := by omega
      exact add_le_add le_rfl (log_le_log (by positivity)
        (Nat.cast_le.mpr (Nat.sub_le _ _)))
    have hh := compare (residual hk ht) (residual hl ht) h4 (le_trans ha.2.1 hx)
    rw [sub_sub_sub_cancel_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) (exp_pos _).le)
  simp

def mixed (b m : ℕ) (K : ℝ) (G : Graph n) : ℝ := totalLog (mix b K m) G

theorem mixed_side (hk : narrow n b K) (hl : narrow n b L)
    (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n) (G : Graph n) :
    mixed b m K G - mixed b m L G ≤ |K-L| * slope n b := by
  have he : partition (mix b K m G) (seen G b) ≤
      exp (|K-L| * slope n b) * partition (mix b L m G) (seen G b) := by
    rw [as_sum,as_sum,mul_sum]
    apply sum_le_sum
    intro T _
    unfold mix
    rw [mul_sum]
    exact sum_le_sum fun U _ => fixed_cmp hk hl hn hm _ _
  have hx := log_le_log ((mix_pack G).positive _) he
  rw [log_mul (exp_pos _).ne' ((mix_pack G).positive _).ne',log_exp] at hx
  exact sub_le_iff_le_add.mpr hx

theorem mixed_lipschitz (hk : narrow n b K) (hl : narrow n b L)
    (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n) (G : Graph n) :
    |mixed b m K G - mixed b m L G| ≤ |K-L| * slope n b := by
  have hx := mixed_side hl hk hn hm G
  rw [abs_sub_comm L K] at hx
  exact abs_le.mpr ⟨by linarith,mixed_side hk hl hn hm G⟩
end Response.Zigzag.Tilt

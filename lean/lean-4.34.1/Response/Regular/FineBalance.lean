module

public import Response.Regular.UniformWildLog
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

structure FineBalance (k d : ℕ) (p : ℝ) : Prop where
  large : 10^50 ≤ (k:ℝ)
  discount : 4/(k:ℝ) ≤ 1/10^20 * softCut k
  floor : 1-1/10^20 ≤ (q p k)^2
  cap : (q p k/(1-p)^2)^2 ≤ 1+1/10^20
  hard : (1-1/10^20)/k ≤ p*(1-p)/q p k
  wild : (1-k*p)/q p k ≤ (1/2+1/10^16)/k
  centre : (1/2-1/10^16)/k ≤ Y p k (d+1)/Z p k (d+1)

theorem fine_discount {k : ℕ} (hk : 2 ≤ (k:ℝ)) (l : 2000 ≤ log k) :
    4/(k:ℝ) ≤ 1/10^20 * softCut k := by
  have p : 0 < (k:ℝ) := by linarith
  have u : 0 < (k:ℝ)-1 := by linarith
  have g : log k - log 2 ≤ log ((k:ℝ)-1) := by
    rw [← log_div p.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have r : 1000 ≤ log ((k:ℝ)-1) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) r 10
  unfold softCut
  rw [← mul_div_assoc,div_le_div_iff₀ p u]
  linarith only [mul_le_mul_of_nonneg_right h p.le,p]

theorem uniform_fine_balance (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → FineBalance k n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    FineBalance (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ x => x.1)
      have fp := g.mono fun _ x => x.2
      have b := q_limit hr h
      have l := b.pow 2
      have v := (band_zero hr h).const_sub 1
      have a := (b.div (v.pow 2) (by norm_num)).pow 2
      have c := ((band_scaled hr h).mul v).div b (by norm_num)
      have e := (wildcard_limit hr hj h fp).div b (by norm_num)
      have u := soft_limit hr (plus_one_window hr hj) h
      norm_num at l a c e
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hr).eventually
          (eventually_ge_atTop ((10:ℝ)^50)),(log_grows hr).eventually (eventually_ge_atTop 2000),
        l.eventually (lt_mem_nhds (by norm_num : (1:ℝ)-1/10^20 < 1)),
        a.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1+1/10^20)),
        c.eventually (lt_mem_nhds (by norm_num : (1:ℝ)-1/10^20<1)),
        e.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/2<1/2+1/10^16)),
        u.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2-1/10^16<1/2))]
        with i size lg lo hi hard wild centre
      change 10^50 ≤ (r i:ℝ) at size
      have kp : 0 < (r i:ℝ) := by linarith
      simp only [Pi.div_apply] at hard wild
      refine ⟨size,fine_discount (by linarith) lg,lo.le,hi.le,?_,?_,?_⟩
      · rw [div_le_iff₀ kp]
        convert hard.le using 1
        ring
      · rw [le_div_iff₀ kp]
        convert wild.le using 1
        ring
      · rw [div_le_iff₀ kp,mul_comm]
        exact centre.le)
  exact w.mono fun _ v n p h b g => v n p h ⟨b,g⟩

end Response.Regular

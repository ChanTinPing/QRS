module

public import Response.Zigzag.PeakCutoff
@[expose] public section
open Filter Real Finset
open scoped Topology
noncomputable section
namespace Response.Zigzag
variable {n b m : ℕ}
theorem choose_lower (hn : 0 < n) (_hm : b ≤ m) (hb : b ≤ n) :
    (((m-b:ℕ):ℝ)/n)^b ≤ (m.choose b:ℝ)/n.choose b := by
  have h1 : (m-b)^b * n.choose b ≤ m.choose b * n^b := by
    apply le_of_mul_le_mul_left _ (Nat.factorial_pos b)
    have hh := Nat.mul_le_mul ((Nat.pow_le_pow_left (show m-b ≤ m+1-b by omega) b).trans
      (m.pow_sub_le_descFactorial b)) (n.descFactorial_le_pow b)
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at hh
    linarith
  have h2 : 0 < n.choose b := Nat.choose_pos hb
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

theorem squeeze_order {u : ℕ → ℕ} {x y : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hx : OrderAt u x 0) (hy : ∀ᶠ i in atTop, x i ≤ y i ∧ y i ≤ 1) :
    OrderAt u y 0 := by
  have hp := (hx.pos.and hy).mono fun _ hi => hi.1.trans_le hi.2.1
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le' hx.rate tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [hx.pos,hy,(large_log.comp hu).eventually (eventually_gt_atTop 0)]
      with i h1 h2 h3
    exact div_le_div_of_nonneg_right (log_le_log h1 h2.1) h3.le
  filter_upwards [hp,hy,(large_log.comp hu).eventually (eventually_gt_atTop 0)]
    with i h1 h2 h3
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos h1.le h2.2) h3.le

theorem share {p : ℝ} {u b s : ℕ → ℕ} (h : Peak u b p) (hs : covers u b s 0) :
    OrderAt u (fun i => ((u i-s i*b i).choose (b i):ℝ)/(u i).choose (b i)) 0 := by
  have hu := h.large
  have hp := (OrderAt.base hu).pos
  have hh := hs.add h.little
  rw [zero_add] at hh
  have ht : ∀ᶠ i in atTop, s i*b i + b i ≤ u i := by
    filter_upwards [hp,hh.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with i hi he
    rw [← add_div] at he
    exact_mod_cast ((div_lt_one hi).mp he).le
  let x (i : ℕ) := ((u i-s i*b i-b i:ℕ):ℝ)/u i
  have hx : Tendsto x atTop (𝓝 1) := by
    have hv := (tendsto_const_nhds (x := (1:ℝ))).sub hh
    rw [sub_zero] at hv
    apply hv.congr'
    filter_upwards [hp,ht] with i hi he
    unfold x
    rw [Nat.sub_sub,Nat.cast_sub he,Nat.cast_add,Nat.cast_mul,sub_div,div_self hi.ne',add_div]
  have hx' : OrderAt u (fun i => x i ^ b i) 0 := by
    have ha := hx.eventually (lt_mem_nhds (zero_lt_one' ℝ))
    refine ⟨ha.mono fun i hi => pow_pos hi _,?_⟩
    have hb := h.size.mul (hx.log one_ne_zero)
    rw [log_one,mul_zero] at hb
    apply hb.congr
    intro i
    rw [log_pow,div_mul_eq_mul_div]
  apply squeeze_order hu hx'
  filter_upwards [ht,h.lt] with i hi hv
  have := Nat.choose_pos hv.le
  exact ⟨choose_lower (Nat.zero_lt_of_lt hv) (by omega) hv.le,
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.choose_mono _ (Nat.sub_le _ _)))⟩
end Response.Zigzag

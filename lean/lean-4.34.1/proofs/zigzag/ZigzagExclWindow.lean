module

public import ZigzagExclTypical
public import ZigzagExclRates
public import ZigzagExclEvent
public import ZigzagMenuWindow
@[expose] public section

/-! The negative comparison in the largest-class menu.
The high-probability conclusion holds at once for all admissible k,
including random choices made after the graph is revealed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Laplace
open Residue

variable {u a b : ℕ → ℕ} {δ d v m r : ℝ} {e : ℕ → ℝ}

set_option maxRecDepth 4096 in
theorem failures_rare (h : Peak u b (1+δ)) (hd : 0 < δ) (hd' : δ < 1)
    (hd₂ : d < 1) (he : OrderAt u e (-δ)) (hr : 0 < r) (hr' : r ≤ 0.001)
    (hm : 0 < m) (hv : m < v) :
    rare (u := u) fun i => univ.filter
      (failures (u i) (b i) (e i) ((u i:ℝ)^d) 1 r ((u i:ℝ)^(m-1)) ((u i:ℝ)^v) ((u i:ℝ)^m)) := by
  have hn := OrderAt.base h.large
  have hl : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  have hx := expense_rate h hd hd' hd₂ he
  have ht := ((hx.add (hn.mul (hn.power (m-1))) h.large).add (hn.power m) h.large).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)).mul hl) h.large
  have hz := ht.smaller (hn.power v) h.large (by
    simp only [max_lt_iff]
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩)
  have hy := ((OrderAt.fixed h.large zero_lt_one).div hn).zero h.large (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [eventually_ready h hd₂ he hr hr' m,hz,hn.pos] with i hi hi' hpos
  rw [fraction,div_le_iff₀ (by positivity),mul_comm (1/(u i:ℝ))]
  refine (simultaneous hi ((u i:ℝ)^v) ((u i:ℝ)^m)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb : expense (u i) (b i) (e i) ((u i:ℝ)^d) 1 + u i*(u i:ℝ)^(m-1) + (u i:ℝ)^m -
      (u i:ℝ)^v ≤ -(log (u i) + log (u i) + log (u i)) := by linarith only [hi']
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by positivity)) ?_
  rw [exp_neg,exp_add,exp_add,exp_log hpos]
  exact le_of_eq (by field_simp)

theorem window (ha : Peak u a δ) (hb : Peak u b (1+δ))
    (hab : ∀ᶠ i in atTop, a i = b i + 1)
    (hd : 1/3 < δ) (hd' : δ < 1) (hd₁ : max δ (1-δ) < d) (hd₂ : d < 1)
    (hv : d-δ < v) (hv' : v < zig δ) :
    rare (u := u) fun i => MenuAnchor.rejects (u i) (a i) (b i) ((u i:ℝ)^d) ((u i:ℝ)^v) := by
  obtain ⟨m,hm,hm'⟩ := exists_between hv
  have hd₀ : δ < d := (le_max_left _ _).trans_lt hd₁
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 := by unfold zig at hv'; linarith
  let rate := m/1000
  have hr : 0 < rate := by unfold rate; linarith
  have hr' : rate ≤ 0.001 := by unfold rate; linarith
  have ht := typical ha (by linarith) hd' hd₀ hd₂ hm₁ hr hr' (by unfold rate;linarith)
  have hc := count_tail (Residue.shift ha) (OrderAt.fixed ha.large (by norm_num : (0:ℝ) < 1/2)) (by linarith)
  have he := MenuAnchor.price_order ha hb hd.le hd'.le
  have hf := failures_rare hb (by linarith) hd' hd₂ he hr hr' hm₀ hm'
  refine rare.sub ((ht.add hc).add hf) ?_
  filter_upwards [hab,MenuAnchor.variation_window ha hb hd.le hd'.le hm] with i hi hi'
  intro G hG
  by_contra hh
  simp only [mem_union,not_or] at hh
  have ht' : Typical (seen G (a i)) ((u i:ℝ)^d) 1 rate ((u i:ℝ)^(m-1)) := by
    by_contra h
    exact hh.1.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc' : count (a i + 1) G = 0 := by
    by_contra h
    have hz : 1 ≤ (count (a i + 1) G:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact hh.1.2 (mem_filter.mpr ⟨mem_univ _,by linarith⟩)
  apply (mem_filter.mp hG).2
  intro k hk hK hχ
  by_contra! hg
  apply hh.2
  rw [hi] at ht' hc' hk hK hg hi' ⊢
  refine mem_filter.mpr ⟨mem_univ _,k,hk.1,?_,hχ,hc',ht',hg.le⟩
  exact fun s hs hs' => hi' k s hk.1 hs' hK hs

#print axioms window
end Response.Zigzag.Replica.Laplace
end

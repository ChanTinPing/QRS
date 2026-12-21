module

public import Response.Zigzag.End
public import Response.Zigzag.Tracking
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag

theorem pred_count {n a : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) :
    expected n (a-1) = expected n a * a * (2:ℝ)^a / (2 * ((n:ℝ) + 1 - a)) := by
  cases a with
  | zero => omega
  | succ a =>
    have hx := Nat.choose_succ_right_eq n a
    have he : (n.choose (a+1):ℝ) * (a+1:ℕ) = (n.choose a:ℝ) * ((n-a:ℕ):ℝ) :=
      by exact_mod_cast hx
    have h0 : 0 < (n:ℝ)-a := sub_pos.mpr (by exact_mod_cast (show a < n by omega))
    rw [Nat.cast_sub (by omega : a ≤ n)] at he
    unfold expected
    rw [Nat.add_sub_cancel,Nat.choose_succ_succ' a 1,Nat.choose_one_right,pow_add,pow_succ]
    rw [Nat.cast_add,Nat.cast_one] at he ⊢
    rw [show (n:ℝ)+1-(a+1) = n-a by ring]
    field_simp
    linarith

variable {u : ℕ → ℕ} {t : ℝ}
theorem cap_amount (hu : Tendsto u atTop atTop) (ht : Tendsto (phase ∘ u) atTop (𝓝 t)) :
    OrderAt u (fun i => expected (u i) (cap (u i))) t := by
  constructor
  · filter_upwards [hu.eventually cap_lt] with i hi
    have : 0 < (u i).choose (cap (u i)) := Nat.choose_pos hi.le
    unfold expected; positivity
  have h := (tracking.comp hu).add ht
  simp only [Function.comp_def,sub_add_cancel,zero_add,theta] at h
  exact h

theorem peak_one (hu : Tendsto u atTop atTop) (ht : Tendsto (phase ∘ u) atTop (𝓝 1)) :
    Peak u (cap ∘ u) :=
  ⟨hu,cap_by_log.comp hu,cap_amount hu ht⟩

theorem high_cost (hu : Tendsto u atTop atTop) : OrderAt u (fun i => (cap (u i):ℝ)) 0 := by
  have h1 := (large_cap.comp hu).eventually (eventually_gt_atTop 0)
  refine ⟨h1,?_⟩
  have hh := (log_ratio.comp (large_cap.comp hu)).mul (cap_by_log.comp hu)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [h1] with i hi
  exact div_mul_div_cancel₀ hi.ne'
theorem peak_previous (hu : Tendsto u atTop atTop) (ht : Tendsto (phase ∘ u) atTop (𝓝 t)) :
    Peak u (fun i => cap (u i) - 1) (1+t) := by
  have hl := large_log.comp hu
  have hi := (large_cap.comp hu).eventually (eventually_ge_atTop 1)
  simp only [Function.comp_apply] at hi
  have hv := hu.eventually cap_lt
  have hr := cap_by_log.comp hu
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl
  refine ⟨hu,?_,?_⟩
  · have hd := hr.sub h1
    rw [sub_zero] at hd
    apply hd.congr'
    filter_upwards [hi] with i hea
    have he : 1 ≤ cap (u i) := by exact_mod_cast hea
    rw [Nat.cast_sub he,Nat.cast_one,sub_div]; rfl
  have h2 : OrderAt u (fun i => (2:ℝ)^(cap (u i))) 2 := by
    refine ⟨Eventually.of_forall fun _ => by positivity,?_⟩
    have hh := hr.mul_const (log 2)
    rw [div_mul_cancel₀ _ base_pos.ne'] at hh
    apply hh.congr
    intro i
    rw [log_pow,Function.comp_apply,div_mul_eq_mul_div]
  have h3 : OrderAt u (fun i => (u i:ℝ)+1-cap (u i)) 1 := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hu))
    have hg := hh.sub (cap_by_n.comp hu)
    simp only [add_zero,sub_zero] at hg
    have he := (OrderAt.base hu).mul (OrderAt.times hu zero_lt_one hg)
    rw [add_zero] at he
    apply he.cong
    filter_upwards [hv] with i hj
    have hp : 0 < (u i:ℝ) := by exact_mod_cast (show 0 < u i by omega)
    simp only [Function.comp_apply]
    field_simp
  have h4 := (((cap_amount hu ht).mul (high_cost hu)).mul h2).div
    ((OrderAt.fixed hu (show (0:ℝ) < 2 by norm_num)).mul h3)
  norm_num at h4
  rw [show 1+t = t+2-1 by ring]
  apply h4.cong
  filter_upwards [hi,hv] with i hj hk
  exact (pred_count (by exact_mod_cast hj) hk.le).symm

theorem peak_zero (hu : Tendsto u atTop atTop) (ht : Tendsto (phase ∘ u) atTop (𝓝 0)) :
    Peak u (fun i => cap (u i) - 1) := by
  simpa using peak_previous hu ht
end Response.Zigzag

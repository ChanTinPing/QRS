module

public import Response.Regular.RatioSeries
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem centre_bound {m : ℝ} (hm : 2 ≤ m) :
    |(2*m+1)*log (m+1)-centre m-3/2| ≤ 20*(log m/m)+m⁻¹ := by
  have a : 0 < m := by linarith
  have b : 0 < m+1 := by positivity
  have g := (log_box b a)
  rw [log_div b.ne' a.ne',add_sub_cancel_left] at g
  have l : 2-m⁻¹ ≤ (2*m+1)*(log (m+1)-log m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g.1 (by positivity))
    field_simp; nlinarith
  have h : (2*m+1)*(log (m+1)-log m) ≤ 2+m⁻¹ := by
    refine (mul_le_mul_of_nonneg_left g.2 (by positivity)).trans_eq ?_
    field_simp
  have k := log_nonneg (show 1 ≤ m by linarith)
  have f := mul_le_mul_of_nonneg_right (ratio_inverse hm) k
  rw [← abs_of_nonneg k,← abs_mul,abs_of_nonneg k] at f
  obtain ⟨x,y⟩ := abs_le.mp f
  unfold centre
  simp only [div_eq_mul_inv] at x y ⊢
  exact abs_le.mpr ⟨by linarith only [l,y],by linarith only [h,x]⟩

theorem locator_bounds {k : ℕ} (hk : 3 ≤ k) :
    let m : ℝ := ((k-1:ℕ):ℝ)
    let e := 20*(log m/m)+m⁻¹
    1/2-e ≤ deficit k (locator k) ∧ deficit k (locator k) ≤ 3/2+e := by
  intro m e
  have hm : 2 ≤ m := by unfold m; exact_mod_cast (show 2 ≤ k-1 by omega)
  have a : 0 < m := by linarith
  have b : 0 < log (ratio m) := (by positivity : 0 < 1/(2*m)).trans_le (ratio_series hm).1
  have c : 0 ≤ centre m := by
    have g := log_nonneg (show 1 ≤ m by linarith)
    unfold centre
    positivity
  have l : centre m ≤ locator k := Nat.le_ceil _
  have u : (locator k:ℝ) < centre m + 1 := Nat.ceil_lt_add_one c
  have eq : (k:ℝ) = m+1 := by unfold m; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  obtain ⟨p,q⟩ := abs_le.mp (centre_bound hm)
  unfold deficit
  rw [eq]
  unfold e
  exact ⟨by linarith,by linarith⟩

theorem locator_interval {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1/2-ε ≤ deficit k (locator k) ∧ deficit k (locator k) ≤ 3/2+ε := by
  have r : Tendsto (fun k : ℕ => k-1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n+1)).mono (fun _ g => by omega)
  have g := ((log_ratio r).const_mul 20).add (inverse_size r)
  norm_num at g
  filter_upwards [g.eventually (gt_mem_nhds hp),eventually_ge_atTop 3] with k h b
  have m := locator_bounds b
  dsimp only at h m
  exact ⟨by linarith [m.1],by linarith [m.2]⟩

end Response.Regular

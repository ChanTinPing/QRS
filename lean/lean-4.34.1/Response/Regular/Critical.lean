module

public import Response.Regular.Endpoint
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular
variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ}

theorem scaled_lower (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (c : ℝ) :
    Tendsto (fun i => (r i:ℝ)*(term₁ (endpoint (r i) c) (r i) (j i) -
      term₂ (endpoint (r i) c) (r i) (j i))) f (𝓝 1) := by
  obtain ⟨a,b,_⟩ := scaled_terms hr hj c
  have h := a.sub (b.mul (inverse_size hr))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [large_size hr] with i p
  have b : 0 < (r i:ℝ) := by linarith
  field_simp

/-- Existence and uniqueness in the full manuscript bracket along
every sequence with j = 2 r log r + o(r). No rate of convergence is required. -/
theorem eventual_unique (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    ∀ᶠ i in f, ∃! p : ℝ, p ∈ Set.Icc (endpoint (r i) (3/5)) (endpoint (r i) (2/5)) ∧
      0 < Z p (r i) (j i) ∧ (1-r i*p)*Z p (r i) (j i) = Y p (r i) (j i) := by
  obtain ⟨_,a,_⟩ := scaled_terms hr hj (3/5)
  obtain ⟨b,c,g⟩ := scaled_terms hr hj (2/5)
  have lo := a.eventually_lt ((rescaled_wild hr (3/5)).mul (scaled_lower hr hj (3/5)))
    (by norm_num)
  have hi := ((rescaled_wild hr (2/5)).mul b).eventually_lt (c.sub (g.const_mul 2))
    (by norm_num)
  have sp := (scaled_speed hr hj (3/5)).eventually_lt (scaled_lower hr hj (2/5)) (by norm_num)
  filter_upwards [lo,hi,sp,hr.eventually (eventually_ge_atTop 2)] with i l u m k
  have kr : 2 ≤ (r i:ℝ) := by exact_mod_cast k
  have rp : 0 < (r i:ℝ) := by linarith
  have p : 0 < (r i:ℝ) - 1 := by linarith
  have pos : 0 < endpoint (r i) (3/5) := by
    unfold endpoint
    exact div_pos (sub_pos.mpr ((div_lt_iff₀ p).mpr (by linarith))) rp
  have le : endpoint (r i) (3/5) ≤ endpoint (r i) (2/5) := by
    unfold endpoint
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right (by norm_num) p.le) _) rp.le
  have cap : r i * endpoint (r i) (2/5) ≤ 1 := by
    unfold endpoint
    rw [mul_div_cancel₀ _ rp.ne']
    exact sub_le_self _ (by positivity)
  refine unique_bracket k pos le cap ?_ ?_ ?_
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
    linarith only [l]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
    linarith only [u]
  · apply lt_of_mul_lt_mul_left _ rp.le
    linarith only [m]

/-- A uniform statement, allowing every integer j in a logarithmic
window, without choosing one rounded degree for each colour count. -/
theorem window_unique (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      |(n:ℝ)-2*k*log k| ≤ C*log k →
      ∃! p : ℝ, p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧
        0 < Z p k n ∧ (1-k*p)*Z p k n = Y p k n := by
  let S : Set (ℕ × ℕ) := {i | |(i.2:ℝ)-2*i.1*log i.1| ≤ C*log i.1}
  let F := comap (Prod.fst : ℕ × ℕ → ℕ) atTop ⊓ principal S
  have r : Tendsto Prod.fst F atTop := tendsto_comap.mono_left inf_le_left
  have s : ∀ᶠ i in F, i ∈ S := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have h : Tendsto (fun i : ℕ × ℕ => (i.2:ℝ)/i.1-2*log i.1) F (𝓝 0) := by
    have b := (log_ratio r).const_mul C
    rw [mul_zero] at b
    have a := b.neg
    rw [neg_zero] at a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [large_size r,s] with i p g
      have l : 0 < (i.1:ℝ) := by linarith
      have u := (abs_le.mp (show |(i.2:ℝ)-2*i.1*log i.1| ≤ C*log i.1 from g)).1
      field_simp
      linarith only [u]
    · filter_upwards [large_size r,s] with i p g
      have l : 0 < (i.1:ℝ) := by linarith
      have u := (abs_le.mp (show |(i.2:ℝ)-2*i.1*log i.1| ≤ C*log i.1 from g)).2
      field_simp
      linarith only [u]
  have w := eventual_unique r (j:=Prod.snd) h
  unfold F at w
  rw [eventually_inf_principal,eventually_comap] at w
  filter_upwards [w] with k e
  exact fun n => e (k,n) rfl

end Response.Regular

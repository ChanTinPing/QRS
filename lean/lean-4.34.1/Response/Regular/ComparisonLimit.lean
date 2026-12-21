module

public import Response.Regular.PortComparison
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem input_large (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    ∀ᶠ i in f, 2 ≤ j i := by
  filter_upwards [large_size hr,(log_grows hr).eventually (eventually_ge_atTop 2),
    hj.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0))] with i k l a
  have b : 2 ≤ (j i:ℝ)/r i := by linarith
  rw [le_div_iff₀ (by linarith : 0 < (r i:ℝ))] at b
  exact_mod_cast (by linarith : 2 ≤ (j i:ℝ))

/-- No rate of growth or regularity condition is imposed on the coupling.
All bounds hold simultaneously for all couplings of the two planted stars. -/
theorem comparison_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0))
    (band : ∀ᶠ i in f, p i ∈ Set.Icc (endpoint (r i) (3/5)) (endpoint (r i) (2/5)))
    (fp : ∀ᶠ i in f, (1-r i*p i)*Z (p i) (r i) (j i) = Y (p i) (r i) (j i)) :
    ∀ᶠ i in f, PortComparison (Fin (r i)) (j i) (p i) := by
  have h := band_of_interval hr band
  have w := plus_one_window hr hj
  have n := input_large hr w
  obtain ⟨u,v⟩ := absorption_limits hr w h n
  have z := scaled_Z hr hj h
  filter_upwards [large_size hr,(log_grows hr).eventually (eventually_ge_atTop 4),fp,
    z.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3)),
    eventually_balanced hr hj h fp,floor_cap hr h,
    u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    v.eventually (gt_mem_nhds (by norm_num : (14376960:ℝ)<15000000))]
    with i k l e b a m g bl lf th est
  have t : 0 < (r i:ℝ) := by linarith
  exact derive_comparison (Fintype.card_fin _) t l e (pos_of_mul_pos_right b t.le)
    (pos_of_mul_pos_right a t.le) (sub_pos.mp (pos_of_mul_pos_right m t.le))
    (by linarith) bl lf th.le est.le

private theorem window_converges {C : ℝ}
    (hr : Tendsto r f atTop)
    (s : ∀ᶠ i in f, |(j i:ℝ)-2*(r i)*log (r i)| ≤ C*log (r i)) :
    Tendsto (fun i => (j i:ℝ)/(r i)-2*log (r i)) f (𝓝 0) := by
    have b := (log_ratio hr).const_mul C
    rw [mul_zero] at b
    have a := b.neg
    rw [neg_zero] at a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [large_size hr,s] with i p g
      have l : 0 < ((r i):ℝ) := by linarith
      have u := (abs_le.mp (show |(j i:ℝ)-2*(r i)*log (r i)| ≤ C*log (r i) from g)).1
      field_simp
      linarith only [u]
    · filter_upwards [large_size hr,s] with i p g
      have l : 0 < ((r i):ℝ) := by linarith
      have u := (abs_le.mp (show |(j i:ℝ)-2*(r i)*log (r i)| ≤ C*log (r i) from g)).2
      field_simp
      linarith only [u]

private theorem uniform_transfer {A B : Type} {f : Filter A} (S P : A → B → Prop)
    (h : ∀ {α : Type} {g : Filter α} {r : α → A} {p : α → B},
      Tendsto r g f → (∀ᶠ i in g, S (r i) (p i)) → ∀ᶠ i in g, P (r i) (p i)) :
    ∀ᶠ k in f, ∀ t, S k t → P k t := by
  let T := {i : A × B | S i.1 i.2}
  let F := comap (Prod.fst : A × B → A) f ⊓ principal T
  have r : Tendsto Prod.fst F f := tendsto_comap.mono_left inf_le_left
  have s : ∀ᶠ i in F, i ∈ T := eventually_inf_principal.mpr (Eventually.of_forall fun _ e => e)
  have w := h (p:=Prod.snd) r s
  unfold F at w
  rw [eventually_inf_principal,eventually_comap] at w
  filter_upwards [w] with k e
  exact fun t => e (k,t) rfl

theorem window_transfer (C : ℝ) (Q P : ℕ → ℕ → ℝ → Prop)
    (transfer : ∀ {α : Type} {f : Filter α} {r j : α → ℕ} {p : α → ℝ},
      Tendsto r f atTop →
      Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0) →
      (∀ᶠ i in f, Q (r i) (j i) (p i)) →
      ∀ᶠ i in f, P (r i) (j i) (p i)) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      Q k n p → P k n p := by
  have w := uniform_transfer (f:=atTop)
    (fun k (t : ℕ × ℝ) => |(t.1:ℝ)-2*(k:ℕ)*log k| ≤ C*log k ∧ Q k t.1 t.2)
    (fun k t => P k t.1 t.2) (by
      intro α g r p hr hs
      exact transfer (p:=fun i => (p i).2) (j:=fun i => (p i).1) hr
        (window_converges (C:=C) hr (hs.mono fun _ e => e.1))
        (hs.mono fun _ e => e.2))
  exact w.mono fun _ e n p l b => e (n,p) ⟨l,b⟩

/-- Uniformly in both the omitted-position input count n and the
solution of the recurrence. All valid word couplings are included. -/
theorem uniform_comparison (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → PortComparison (Fin k) n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => PortComparison (Fin k) n p) (fun hr hj h =>
      comparison_limit hr hj (h.mono fun _ g => g.1) (h.mono fun _ g => g.2))
  exact w.mono fun _ e n p h b g => e n p h ⟨b,g⟩

end Response.Regular

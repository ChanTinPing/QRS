module

public import RegularPlantedSingle
public import Response.Regular.LowBroad
@[expose] public section

/-! The two marginals of a supported pair tape enter any fixed single-star
relative window. Strict bounds on reference centre frequencies persist
through the shrinking pair window. -/
open Filter Finset Real Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked

variable {k d N : ℕ} {p : ℝ} {η : ℕ → ℝ}

private theorem pair_window_of_nonzero (x : Fin N → Star k (d+1) × Star k (d+1))
    (hx : pairTilt k d p η N (histogram x) ≠ 0) :
    ∃ y : Fin N → TwoWords (Fin k) d, wordsEmbedding k d ∘ y = x ∧
      histogram y ∈ Mesh.Chart.window (wordPorts (C:=Fin k)) (pairedLaw p) N (η N) := by
  unfold pairTilt at hx
  obtain ⟨y, rfl⟩ := windowTilt_preimage _ _ _ _ hx
  rw [windowTilt_image] at hx
  refine ⟨y, rfl, ?_⟩
  by_contra outside
  exact hx (ite_eq_right outside)

private theorem fiber_abs_sub_le {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (f : X → A) (a : A) (u v : X → ℝ) {ε : ℝ} (nn : 0 ≤ ε)
    (close : ∀ x, |u x - v x| ≤ ε) :
    |fiber f u a - fiber f v a| ≤ (Fintype.card X:ℝ) * ε := by
  unfold fiber
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => ε) fun x _ => ?_).trans_eq ?_)
  · by_cases h : f x = a
    · simpa only [ite_eq_left h] using close x
    · simpa only [ite_eq_right h, sub_self, abs_zero] using nn
  · rw [sum_const, nsmul_eq_mul, card_univ]

private theorem pair_fiber_close {A : Type} [Fintype A] [DecidableEq A]
    (x : Fin N → TwoWords (Fin k) d) (hN : 0 < Fintype.card (Fin N))
    (hx : histogram x ∈ Mesh.Chart.window (wordPorts (C:=Fin k)) (pairedLaw p) N (η N))
    (f : TwoWords (Fin k) d → A) (a : A) :
    |fiber f (Low.sample x hN).w a - fiber f (pairedLaw p) a| ≤
      (Fintype.card (TwoWords (Fin k) d):ℝ) * |η N| := by
  refine fiber_abs_sub_le _ _ _ _ (abs_nonneg _) fun w => ?_
  have h := (Mesh.Chart.mem.mp hx).2 w
  have hfreq : (Low.sample x hN).w w = Pivot.freq N (histogram x) w := by
    change (histogram x w:ℝ) / Fintype.card (Fin N) = (histogram x w:ℝ) / N
    rw [Fintype.card_fin]
  rw [hfreq]
  exact h.trans (le_abs_self _)

private theorem fst_fiber (g : FixedInput (Fin k) d p) (a : GoodWord (Fin k) (d+1)) :
    fiber Prod.fst (pairedLaw p) a = starLaw p a.val := by
  unfold fiber
  rw [Fintype.sum_prod_type, sum_eq_single a]
  · simp only [pairedLaw, ↓reduceIte]
    rw [← mul_sum, good_total g.star_pos, mul_one]
  · intro b _ hb
    exact sum_eq_zero fun _ _ => ite_eq_right hb
  · simp

private theorem snd_fiber (g : FixedInput (Fin k) d p) (a : GoodWord (Fin k) (d+1)) :
    fiber Prod.snd (pairedLaw p) a = starLaw p a.val := by
  unfold fiber
  rw [Fintype.sum_prod_type, sum_comm, sum_eq_single a]
  · simp only [pairedLaw, ↓reduceIte]
    rw [← sum_mul, good_total g.star_pos, one_mul]
  · intro b _ hb
    exact sum_eq_zero fun _ _ => ite_eq_right hb
  · simp

private theorem error_tendsto {l : Filter ℕ} (hη : Tendsto η l (𝓝 0)) :
    Tendsto (fun N => (Fintype.card (TwoWords (Fin k) d):ℝ) * |η N|) l (𝓝 0) := by
  simpa only [abs_zero, mul_zero] using hη.abs.const_mul (Fintype.card (TwoWords (Fin k) d):ℝ)

private theorem inside_of_marginal
    (x : Fin N → TwoWords (Fin k) d) (hN : 0 < Fintype.card (Fin N))
    (hx : histogram x ∈ Mesh.Chart.window (wordPorts (C:=Fin k)) (pairedLaw p) N (η N))
    (f : TwoWords (Fin k) d → GoodWord (Fin k) (d+1))
    (marginal : ∀ w, fiber f (pairedLaw p) w = starLaw p w.val) (t : ℝ)
    (small : ∀ w : GoodWord (Fin k) (d+1),
      (Fintype.card (TwoWords (Fin k) d):ℝ) * |η N| <
        min ((1 - exp (-t)) * starLaw p w.val) ((exp t - 1) * starLaw p w.val)) :
    Low.project x f ∈ Low.inside (Fin N) k d p t := by
  refine mem_filter.mpr ⟨mem_univ _, fun w => ?_⟩
  have hist : histogram (Low.project x f) w.val = histogram (f ∘ x) w := by
    simp only [hist_sum, Low.project, Function.comp_apply, Subtype.val_inj]
  rw [hist, ← Low.sample_fiber x hN f w]
  have close := pair_fiber_close x hN hx f w
  rw [marginal] at close
  obtain ⟨lo, hi⟩ := abs_le.mp close
  have a := (small w).trans_le (min_le_left _ _)
  have b := (small w).trans_le (min_le_right _ _)
  constructor
  · apply (inv_mul_le_iff₀ (exp_pos t)).mp
    rw [← exp_neg]
    linarith
  · linarith

theorem pairTilt_inside (g : FixedInput (Fin k) d p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hη : Tendsto η l (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N in l, ∀ x : Fin N → Star k (d+1) × Star k (d+1),
      pairTilt k d p η N (histogram x) ≠ 0 →
      Prod.fst ∘ x ∈ Low.inside (Fin N) k d p t ∧
      Prod.snd ∘ x ∈ Low.inside (Fin N) k d p t := by
  have small : ∀ᶠ N in l, ∀ w : GoodWord (Fin k) (d+1),
      (Fintype.card (TwoWords (Fin k) d):ℝ) * |η N| <
        min ((1 - exp (-t)) * starLaw p w.val) ((exp t - 1) * starLaw p w.val) := by
    refine eventually_all.mpr fun w => (error_tendsto (k:=k) (d:=d) hη).eventually (gt_mem_nhds ?_)
    have pos : 0 < starLaw p w.val := by
      rw [starLaw, ite_eq_left w.property]
      exact div_pos (prod_pos fun i _ => g.letter (w.val i)) g.star_pos
    exact lt_min
      (mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) pos)
      (mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr ht)) pos)
  filter_upwards [small, (eventually_gt_atTop 0).filter_mono hl] with N h hN x hx
  obtain ⟨y, rfl, hy⟩ := pair_window_of_nonzero x hx
  have hcard : 0 < Fintype.card (Fin N) := by simpa only [Fintype.card_fin]
  exact ⟨inside_of_marginal y hcard hy Prod.fst (fst_fiber g) t h,
    inside_of_marginal y hcard hy Prod.snd (snd_fiber g) t h⟩

theorem pairTilt_centre_cap {l : Filter ℕ} (hl : l ≤ atTop) (hη : Tendsto η l (𝓝 0))
    {cap : ℝ} (ref : ∀ i j : Fin k, fiber centres (pairedLaw (d:=d+1) p) (some i,some j) < cap) :
    ∀ᶠ N in l, ∀ x : Fin N → Star k (d+1) × Star k (d+1),
      pairTilt k d p η N (histogram x) ≠ 0 → ∀ i j : Fin k,
      (histogram (fun v => (centreTape (Prod.fst ∘ x) v, centreTape (Prod.snd ∘ x) v))
        (some i,some j):ℝ) / N ≤ cap := by
  have small : ∀ᶠ N in l, ∀ i j : Fin k,
      (Fintype.card (TwoWords (Fin k) d):ℝ) * |η N| <
        cap - fiber centres (pairedLaw (d:=d+1) p) (some i,some j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (error_tendsto (k:=k) (d:=d) hη).eventually (gt_mem_nhds (sub_pos.mpr (ref i j)))
  filter_upwards [small, (eventually_gt_atTop 0).filter_mono hl] with N h hN x hx i j
  obtain ⟨y, rfl, hy⟩ := pair_window_of_nonzero x hx
  have hcard : 0 < Fintype.card (Fin N) := by simpa only [Fintype.card_fin]
  have close := pair_fiber_close y hcard hy centres (some i,some j)
  have bound := (abs_le.mp close).2.trans (h i j).le
  rw [Low.sample_fiber, Fintype.card_fin] at bound
  change (histogram (centres ∘ y) (some i,some j):ℝ) / N ≤ cap
  linarith

theorem paired_centre_reference_le (g : FixedInput (Fin k) d p) (i j : Fin k) :
    fiber centres (pairedLaw (d:=d+1) p) (some i,some j) ≤ 1 / (k:ℝ)^2 := by
  have pos (a : Option (Fin k)) :
      0 ≤ plantedLetter (Fin k) (centreHard k (d+1) p) a := by
    have eq := signal_weight g.star_pos a
    rw [Fintype.card_fin] at eq
    rw [← eq]
    refine sum_nonneg fun w _ => mul_nonneg ?_ (by split <;> norm_num)
    rw [starLaw, ite_eq_left w.property]
    exact div_nonneg (prod_nonneg fun i _ => (g.letter (w.val i)).le) g.star_pos.le
  have hk : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hn : 0 ≤ 1 - (k:ℝ) * centreHard k (d+1) p := by
    simpa only [plantedLetter, Fintype.card_fin] using pos none
  have h : centreHard k (d+1) p ≤ 1 / (k:ℝ) := by
    apply (le_div_iff₀ hk).mpr
    linarith only [hn]
  rw [paired_centres g.star_pos, Fintype.card_fin]
  change centreHard k (d+1) p * centreHard k (d+1) p ≤ 1 / (k:ℝ)^2
  calc
    _ ≤ (1/(k:ℝ)) * (1/k) := mul_le_mul h h (pos (some i)) (by positivity)
    _ = _ := by rw [div_mul_div_comm, one_mul, pow_two]

theorem pairTilt_hardOverlap (g : FixedInput (Fin k) d p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hη : Tendsto η l (𝓝 0)) {δ : ℝ} (large : (k:ℝ)⁻¹ < 5*δ) :
    ∀ᶠ N in l, ∀ x : Fin N → Star k (d+1) × Star k (d+1),
      pairTilt k d p η N (histogram x) ≠ 0 → ∀ i j : Fin k,
      hardOverlap k (centreTape (Prod.fst ∘ x)) (centreTape (Prod.snd ∘ x)) i j ≤ 5*δ := by
  have hk : 0 < (k:ℝ) := by
    have many := g.many
    rw [Fintype.card_fin] at many
    exact_mod_cast (by omega : 0 < k)
  have ref (i j : Fin k) : fiber centres (pairedLaw (d:=d+1) p) (some i,some j) < 5*δ/k := by
    refine (paired_centre_reference_le g i j).trans_lt ((lt_div_iff₀ hk).mpr ?_)
    convert large using 1
    field_simp
  filter_upwards [pairTilt_centre_cap hl hη ref] with N h x hx i j
  have bound := (le_div_iff₀ hk).mp (h x hx i j)
  rw [hardOverlap, measuredOverlap, Fintype.card_fin, mul_comm (k:ℝ)]
  exact bound

end Response.Regular.PairingLimit.Planted

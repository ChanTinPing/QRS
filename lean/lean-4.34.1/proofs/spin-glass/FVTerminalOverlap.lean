module

public import FVTerminalMax
@[expose] public section

/-!
# The sum of binary deficits equals the mean square overlap deficit
-/

namespace FVTerminal
open SpinChain FiniteField MeasureTheory Real ChainOrder
noncomputable section

variable {s n L : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {per : Bool} {β σ : ℝ} {p : Spin L → ℝ}

def offset (h : s+n ≤ L) (i : Fin n) : Fin L := ⟨s+i.val,by omega⟩

theorem offset_strict (h : s+n ≤ L) : StrictMono (offset h) := by
  intro i k hlt
  exact Nat.add_lt_add_left hlt s

theorem fits (hb : 0 < β) (hσ : 0 ≤ σ) (per : Bool) (h : s+n ≤ L)
    {e : Edge n} (he : e ∈ upper n) :
    (embed (offset h) e).1 < (embed (offset h) e).2 ∧
      β * (n : ℝ)^(-σ) ≤ amplitude per β σ (embed (offset h) e) := by
  have h₀ := (Finset.mem_filter.mp he).2
  have h₁ : (embed (offset h) e).1 < (embed (offset h) e).2 := offset_strict h h₀
  have h₂ := dist_le per (embed (offset h) e) (Nat.le_add_right s e.1.val)
    (show (embed (offset h) e).2.val < s+n from Nat.add_lt_add_left e.2.isLt s) h₁
  rw [Nat.add_sub_cancel_left] at h₂
  rw [amplitude, ite_eq_left h₁]
  exact ⟨h₁,mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
    (by exact_mod_cast h₂.1) (by exact_mod_cast h₂.2) (neg_nonpos.mpr hσ)) hb.le⟩

def rawSq (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (s n : ℕ) (g : Draw L) :=
  pair (gibbs per β σ p g) (fun w => meanOn (site w) s n ^ 2)

def rawAbs (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (s n : ℕ) (g : Draw L) :=
  pair (gibbs per β σ p g) (fun w => |meanOn (site w) s n|)

private theorem expand (h : s+n ≤ L) (w : Spin L × Spin L) :
    (n:ℝ)^2 * meanOn (site w) s n ^ 2 =
      ∑ e : Edge n, bond w.1 (embed (offset h) e) * bond w.2 (embed (offset h) e) := by
  have he : (n:ℝ) * meanOn (site w) s n = ∑ i : Fin n, site w (offset h i) := by
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [meanOn, mul_div_cancel₀ _ hn', Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    exact (Fin.sum_univ_eq_sum_range (fun i => site w (s+i)) n).symm
  rw [← mul_pow, he, sq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [site,bond,embed]
  ring

private theorem expand_corr (h : s+n ≤ L) (g : Draw L) :
    (n:ℝ)^2 * rawSq per β σ p s n g =
      ∑ e : Edge n, corr per β σ p (embed (offset h) e) g ^ 2 := by
  let q := gibbs per β σ p g
  have hh (e : Edge n) :
      corr per β σ p (embed (offset h) e) g ^ 2 =
      ∑ w : Spin L × Spin L, Covariance.base q q w *
        (bond w.1 (embed (offset h) e) * bond w.2 (embed (offset h) e)) := by
    unfold corr Covariance.mean
    rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Covariance.base q
    ring
  unfold rawSq pair Covariance.mean
  simp only [hh]
  rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Edge n)))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_left_comm, expand h, Finset.mul_sum]

private theorem double (f : Edge n → ℝ) (hs : ∀ e, f e.swap = f e)
    (hd : ∀ i, f (i,i) = 0) : ∑ e, f e = 2 * ∑ e ∈ upper n, f e := by
  let F := fun e : Edge n => if e.1 < e.2 then f e else 0
  have hf (e : Edge n) : f e = F e + F e.swap := by
    rcases e with ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [F, h, not_lt.mpr h.le]
    · subst j; simp [hd, F]
    · have := hs (i,j)
      simpa [F, h, not_lt.mpr h.le] using this.symm
  have he : ∑ e ∈ upper n, f e = ∑ e, F e := Finset.sum_filter _ _
  rw [he]
  calc
    _ = ∑ e, (F e + F e.swap) := Finset.sum_congr rfl fun e _ => hf e
    _ = _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact congrArg ((∑ e, F e) + ·) (Equiv.sum_comp (Equiv.prodComm _ _) F)

private theorem total_loss (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (h : s+n ≤ L) (g : Draw L) :
    (n:ℝ)^2 * (1 - rawSq per β σ p s n g) =
      2 * ∑ e ∈ upper n, loss per β σ p (embed (offset h) e) g := by
  let f := fun e : Edge n => loss per β σ p (embed (offset h) e) g
  have hs (e : Edge n) : f e.swap = f e := by
    have he (x : Spin L) : bond x (embed (offset h) e.swap) = bond x (embed (offset h) e) :=
      mul_comm _ _
    simp only [f,loss,corr,he]
  have hd (i : Fin n) : f (i,i) = 0 := by
    have he (x : Spin L) : bond x (embed (offset h) (i,i)) = 1 := by
      change SpinChain.sign x (offset h i) * SpinChain.sign x (offset h i) = 1
      rw [← sq, ← sq_abs, abs_sign, one_pow]
    simp [f,loss,corr,he,Covariance.mean,gibbs_total hp hn]
  rw [← double f hs hd, mul_sub, expand_corr h]
  simp only [f,loss,Finset.sum_sub_distrib]
  simp [Edge,sq]

theorem pair_int (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (F : Spin L × Spin L → ℝ) :
    Integrable (fun g => pair (gibbs per β σ p g) F) (iid ν (Edge L)) := by
  refine int_bound ?_ (∑ w, |F w|) fun g => pair_bound hp hn F g
  · unfold pair Covariance.mean Covariance.base
    exact Finset.measurable_fun_sum _ fun w _ =>
      ((measurable_gibbs _ _ _ _ w.1).mul (measurable_gibbs _ _ _ _ w.2)).mul_const _
where
  pair_bound (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
      (F : Spin L × Spin L → ℝ) (g : Draw L) : |pair (gibbs per β σ p g) F| ≤ ∑ w, |F w| := by
    let q := gibbs per β σ p g
    have he : ∀ w, 0 ≤ Covariance.base q q w :=
      Covariance.base_nonneg (gibbs_nonneg hp _) (gibbs_nonneg hp _)
    have ht : ∑ w, Covariance.base q q w = 1 :=
      Covariance.base_total (gibbs_total hp hn _) (gibbs_total hp hn _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    rw [abs_mul, abs_of_nonneg (he w)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
      (fun j _ => he j) hw).trans_eq ht)

theorem identity (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (h : s+n ≤ L) :
    (n:ℝ)^2 * (1 - ∫ g, rawSq per β σ p s n g ∂iid ν (Edge L)) =
      2 * ∑ e ∈ upper n, ∫ g, loss per β σ p (embed (offset h) e) g ∂iid ν (Edge L) := by
  have hq : Integrable (rawSq per β σ p s n) (iid ν (Edge L)) := pair_int hp hn _
  have hu := integral_congr_ae (μ := iid ν (Edge L))
    (f := fun g => (n:ℝ)^2 * (1 - rawSq per β σ p s n g))
    (g := fun g => 2 * ∑ e ∈ upper n, loss per β σ p (embed (offset h) e) g)
    (ae_of_all _ fun g => total_loss hp hn h g)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun e _ => loss_int hp hn _,
    integral_sub (integrable_const _) hq, integral_const, probReal_univ, one_smul] at hu
  exact hu

theorem sq_le_abs (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (h : s+n ≤ L) (hn' : 0 < n) :
    (∫ g, rawSq per β σ p s n g ∂iid ν (Edge L)) ≤
    (∫ g, rawAbs per β σ p s n g ∂iid ν (Edge L)) := by
  unfold rawSq rawAbs
  refine integral_mono (pair_int hp hn _) (pair_int hp hn _) fun g => ?_
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
    (Covariance.base_nonneg (gibbs_nonneg hp _) (gibbs_nonneg hp _) w)
  dsimp only
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mean_bound (X := site) (fun z i _ => abs_site z i) h hn' w)

theorem aggregated (hp : ∀ x, 0 ≤ p x) (hp' : ∑ x, p x ≠ 0) (h : s+n ≤ L)
    (hn : 0 < n) (hb : 0 < β) (hσ : 0 ≤ σ) (hm : 0 ≤ mass ν) :
    min 1 (β * (n:ℝ)^(-σ)) * mass ν *
      ((n:ℝ)^2 * (1 - ∫ g, rawSq per β σ p s n g ∂iid ν (Edge L))) ≤
      36 * n * √(n:ℝ) := by
  rw [identity hp hp' h, mul_left_comm]
  have h₁ := max_gain (per := per) (β := β) (σ := σ) ν
    (offset_strict h).injective hn hp hp'
  have h₂ := Finset.sum_le_sum (s := upper n) fun e he =>
    edge_bound hp hp' hm (by positivity) (fits hb hσ per h he).1 (fits hb hσ per h he).2
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h₂
  linarith

theorem fixed (hp : ∀ x, 0 ≤ p x) (hp' : ∑ x, p x ≠ 0) (h : s+n ≤ L)
    (hn : 0 < n) (hb : 0 < β) (hσ : 0 ≤ σ) {t ε : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ β * (n:ℝ)^(-σ)) (hε : 0 ≤ ε)
    (hk : (∫ x, kernel t x ∂ν.prod ν) ≤ (ε/2)^2) :
    1 - (∫ g, rawSq per β σ p s n g ∂iid ν (Edge L)) ≤ ε := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  rw [identity hp hp' h]
  have h₂ := Finset.sum_le_sum (s := upper n) fun e he =>
    edge_concentrated hp hp' ht (show 0 ≤ ε/2 by linarith) hk (fits hb hσ per h he).1
      (ht'.trans (fits hb hσ per h he).2)
  have h₃ : (↑(upper n).card : ℝ) ≤ (n:ℝ)^2 := by
    have hu : (upper n).card ≤ n^2 := by
      simpa [Edge,sq] using ((upper n).card_le_univ)
    exact_mod_cast hu
  rw [Finset.sum_const,nsmul_eq_mul] at h₂
  linarith [mul_le_mul_of_nonneg_right h₃ hε]

end
end FVTerminal

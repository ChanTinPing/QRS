module

public import FVGibbsReversal
@[expose] public section

/-!
# Simultaneously good volumes for the distance-ordered fields

Choose one deterministic radius per site and accuracy. A countable
error allocation and Markov's inequality give a bound uniform over the
volume. Changing one coupling enlarges the permitted constant but
leaves every sufficiently remote tail unchanged.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight Real
open InfiniteExterior (Ω)
open scoped Topology ENNReal NNReal
noncomputable section

abbrev Radii := ℤ → ℕ → ℕ

def tol (t : ℕ) : ℝ := 1 / ((t:ℝ)+1)

theorem tol_pos (t : ℕ) : 0 < tol t := by unfold tol; positivity

theorem tol_limit : Tendsto tol atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact ht.const_div_atTop 1

def good (β σ : ℝ) (j : Selection) (R : Radii) (K n : ℕ) : Set Ω :=
  {ω | ∀ i ∈ block j n, ∀ t ≥ K, risk β σ j n ω i (R i t) (tol t) ≤ (K:ℝ) * tol t}

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

theorem good_measurable (β σ : ℝ) (j : Selection) (R : Radii) (K n : ℕ) :
    MeasurableSet (good β σ j R K n) := by
  simp only [good, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_risk _ _ _ _ _ _ _) measurable_const

theorem risk_nonneg (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) :
    0 ≤ risk β σ j n ω i r ε := ENNReal.toReal_nonneg

theorem risk_le_one (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) :
    risk β σ j n ω i r ε ≤ 1 := by
  unfold risk
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

theorem integrable_risk (β σ : ℝ) (j : Selection) (n : ℕ) (i : ℤ) (r : ℕ) (ε : ℝ) :
    Integrable (fun ω => risk β σ j n ω i r ε) (μ ν) := by
  refine .of_bound (measurable_risk _ _ _ _ _ _ _).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (risk_nonneg _ _ _ _ _ _ _ _)]
  exact risk_le_one _ _ _ _ _ _ _ _

theorem choose_radii (hb : TailBound ν β σ j) :
    ∃ R : Radii, (∀ i t, t ≤ R i t) ∧ ∀ n, (μ ν).real (good β σ j R 1 n)ᶜ ≤ 1/8 := by
  obtain ⟨a,ha,hs⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/8)).ne' (ℤ × ℕ)
  have pick (i : ℤ) (t : ℕ) := hb i (tol t) (tol t * (a (i,t):ℝ)) (tol_pos t)
    (mul_pos (tol_pos t) (NNReal.coe_pos.mpr (ha _)))
  choose S hS using pick
  let R : Radii := fun i t => max t (S i t)
  refine ⟨R, fun _ _ => le_max_left _ _, ?_⟩
  intro n
  let A := fun p : ℤ × ℕ =>
    {ω | p.1 ∈ block j n ∧ tol p.2 ≤ risk β σ j n ω p.1 (R p.1 p.2) (tol p.2)}
  have badprob (p : ℤ × ℕ) : μ ν (A p) ≤ (a p : ℝ≥0∞) := by
    rcases p with ⟨i,t⟩
    by_cases h : i ∈ block j n
    · have ht := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (μ ν) (fun ω => risk_nonneg β σ j n ω i (R i t) (tol t)))
        (integrable_risk β σ j n i (R i t) (tol t)) (tol t)
      have hu := (mul_le_mul_iff_right₀ (tol_pos t)).mp
        (ht.trans (hS i t _ (le_max_right _ _) n h))
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
      simpa only [A,h,true_and,ENNReal.coe_toReal,measureReal_def] using hu
    · simp [A,h]
  have sub : (good β σ j R 1 n)ᶜ ⊆ ⋃ p, A p := by
    intro ω h
    change ¬ ∀ i ∈ block j n, ∀ t ≥ 1, risk β σ j n ω i (R i t) (tol t) ≤ (1:ℕ) * tol t at h
    push Not at h
    obtain ⟨i,hi,t,_,ht⟩ := h
    exact Set.mem_iUnion.mpr ⟨(i,t),hi,by simpa using ht.le⟩
  have h := (measure_mono sub).trans ((measure_iUnion_le A).trans
    ((tsum_le_tsum badprob).trans hs.le))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

private theorem tilt_mass {X : Type} [Fintype X] [Nonempty X] {p f g : X → ℝ} {a : ℝ}
    (hp : ∀ x, 0 < p x) (hf : ∀ x, |β * f x - β * g x| ≤ a) (x : X) :
    Covariance.law p f β x ≤ exp (a+a) * Covariance.law p g β x := by
  have h₁ (x : X) : Covariance.ray p f β x ≤ exp a * Covariance.ray p g β x := by
    rw [Covariance.ray, Covariance.ray, mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [(abs_le.mp (hf x)).2])) (hp x).le
  have h₂ : Covariance.norm p g β ≤ exp a * Covariance.norm p f β := by
    rw [Covariance.norm, Covariance.norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Covariance.ray, Covariance.ray, mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [(abs_le.mp (hf y)).1])) (hp y).le
  have hn (h : X → ℝ) : 0 < Covariance.norm p h β :=
    Covariance.norm_pos (fun y => (hp y).le)
      (Finset.sum_pos (fun y _ => hp y) Finset.univ_nonempty).ne' h β
  rw [Covariance.law, Covariance.law, ← mul_div_assoc, div_le_div_iff₀ (hn f) (hn g), exp_add]
  have hr : 0 < Covariance.ray p g β x := mul_pos (hp x) (exp_pos _)
  refine (mul_le_mul (h₁ x) h₂ (hn g).le (mul_pos (exp_pos _) hr).le).trans_eq ?_
  ring

theorem mass_update (β σ : ℝ) (ω : Ω) (a : ℝ) {n : ℕ} {e : Key}
    (hi : e.1 ∈ block j n) (hk : e.2 ∈ block j n) (x : SpinChain.Spin (size n)) :
    let r := |BoundaryTail.shift β σ ω e a|
    mass β σ j n ω x ≤ exp (r+r) * mass β σ j n (Function.update ω e a) x := by
  intro r
  unfold mass ChainBoundary.law
  have he := field_update (L := size n) (e := e) hi.1 hk.2 σ ω a
  rw [← he]
  apply tilt_mass (fun _ => exp_pos _)
  intro y
  have hu : β * SpinChain.energy false σ (project (size n) (left j n) σ
      (Function.update ω e a)).1 y = β * SpinChain.energy false σ
      (project (size n) (left j n) σ ω).1 y + BoundaryTail.shift β σ ω e a *
        (bit (left j n) e.1 y * bit (left j n) e.2 y) :=
    BoundaryTail.energy_change hi hk β σ ω a y
  rw [hu, ← sub_sub, sub_self, zero_sub, abs_neg, abs_mul,
    abs_mul, bit_abs, bit_abs, one_mul, mul_one]

theorem same_tail (β σ : ℝ) (ω : Ω) (a : ℝ) (e : Key) (i : ℤ) {r : ℕ} (ε : ℝ)
    (hr : (e.1 - e.2).natAbs ≤ r) :
    bad β σ ω i r ε = bad β σ (Function.update ω e a) i r ε := by
  have he (k : ℕ) (hk : r ≤ k) (u : ℤ) (hu : u = i-(k+1:ℕ) ∨ u = i+(k+1:ℕ)) :
      coeff β σ (Function.update ω e a) i u = coeff β σ ω i u := by
    have h : (min i u, max i u) ≠ e := by
      intro h
      rw [← h] at hr
      simp only at hr
      rcases hu with h|h <;> omega
    rw [coeff, coeff, Function.update_of_ne h]
  have ht (s : Config) (m : ℕ) (hm : r < m) :
      trunc β σ ω i m s - trunc β σ ω i r s =
      trunc β σ (Function.update ω e a) i m s - trunc β σ (Function.update ω e a) i r s := by
    unfold trunc
    rw [← Finset.sum_Ico_eq_sub _ hm.le, ← Finset.sum_Ico_eq_sub _ hm.le]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [he k (Finset.mem_Ico.mp hk).1 _ (Or.inl rfl),
      he k (Finset.mem_Ico.mp hk).1 _ (Or.inr rfl)]
  ext s
  exact exists_congr fun m => and_congr_right fun hm => by rw [ht s m hm]

theorem good_update (β σ : ℝ) (hj : Middle j) {R : Radii} (hR : ∀ i t, t ≤ R i t)
    (ω : Ω) (e : Key) (a : ℝ) (K : ℕ) :
    ∃ k : ℕ, ∀ᶠ n in atTop, Function.update ω e a ∈ good β σ j R K n →
      ω ∈ good β σ j R k n := by
  let r := |BoundaryTail.shift β σ ω e a|
  obtain ⟨k,hk⟩ := exists_nat_gt (exp (r+r) * K)
  let m := max k (max K (e.1-e.2).natAbs)
  have hb : exp (r+r) * K ≤ (m:ℝ) := hk.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  refine ⟨m,?_⟩
  filter_upwards [eventually_atTop.mpr (exhaust hj e.1),
    eventually_atTop.mpr (exhaust hj e.2)] with n h₁ h₂
  intro h i hi t ht
  have hd : (e.1-e.2).natAbs ≤ R i t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (ht.trans (hR _ _))
  have ht' : K ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (tol_pos t).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi t ht') (exp_pos _).le)
  unfold risk
  rw [same_tail β σ ω a e i (tol t) hd, real_plus _ _ _ _ _ (measurable_bad _ _ _ _ _ _),
    real_plus _ _ _ _ _ (measurable_bad _ _ _ _ _ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mass_update β σ ω a h₁ h₂ x)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

end
end FVGibbs

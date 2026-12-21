module

public import FVStep
@[expose] public section

/-!
# Uniform summation by a decreasing reserve

At log length t reserve a constant times t to the power -1/4.
The extra reserve released by one step to a larger interval covers
the entire loss at that step, regardless of which child is worst.
-/
namespace FVStep
open Real MeasureTheory Filter ChainOrder FVScale BlockLoss
open scoped Topology
noncomputable section

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
  {β σ τ C A ε t u : ℝ}

def reserve (σ C t : ℝ) :=
  (√(2 * constant σ C) / (1 - √(√(1 - gap σ)))) / √(√t)

private theorem below_one {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : √x < 1 := by
  simpa using sqrt_lt_sqrt hx h

theorem reserve_nn (hs : 1/2 < σ) (hu : σ < 1) (C t : ℝ) :
    0 ≤ reserve σ C t := by
  have hd := gap_pos hu
  have hp : 0 < 1 - gap σ := by unfold gap; linarith
  have h₁ : √(1 - gap σ) < 1 :=
    below_one hp.le (by linarith)
  have h₂ : 0 < 1 - √(√(1 - gap σ)) := sub_pos.mpr (below_one (sqrt_nonneg _) h₁)
  unfold reserve
  positivity

theorem pay (hs : 1/2 < σ) (hu : σ < 1) (ht : 0 < t) (hu' : 0 < u)
    (h : u ≤ (1 - gap σ) * t) (C : ℝ) :
    reserve σ C t + √(2 * constant σ C) / √(√t) ≤ reserve σ C u := by
  let a := √(√(1 - gap σ))
  let b := √(2 * constant σ C)
  have hρ : 0 < 1 - gap σ := by unfold gap; linarith
  have hd := gap_pos hu
  have ha : a < 1 := below_one (sqrt_nonneg _) (below_one hρ.le (by linarith))
  have ha' : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ b := sqrt_nonneg _
  have hk := sub_pos.mpr ha
  have hm : (b / (1-a) + b) * a ≤ b / (1-a) := by
    have he : b / (1-a) * (1-a) = b := div_mul_cancel₀ _ hk.ne'
    nlinarith [mul_le_mul_of_nonneg_left ha.le hb]
  have hu'' : √(√u) ≤ a * √(√t) := by
    refine (sqrt_le_sqrt (sqrt_le_sqrt h)).trans_eq ?_
    rw [sqrt_mul hρ.le, sqrt_mul (sqrt_nonneg _)]
  change b/(1-a) / √(√t) + b / √(√t) ≤ b/(1-a) / √(√u)
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (b/(1-a)+b) * (a*√(√t)) := mul_le_mul_of_nonneg_left hu'' (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem reserve_small (σ C : ℝ) :
    Tendsto (reserve σ C) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

theorem terminal_small (A : ℝ) :
    Tendsto (fun t : ℝ => A * (exp (-t/2) + exp (-t/6))) atTop (𝓝 0) := by
  have h {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => exp (-t/c)) atTop (𝓝 0) := by
    simp only [neg_div, exp_neg]
    exact (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hc)).inv_tendsto_atTop
  simpa using (tendsto_const_nhds (x := A)).mul
    ((h (by norm_num : (0:ℝ)<2)).add (h (by norm_num : (0:ℝ)<6)))

def Ends (μ : Measure Ω) (X : Ω → ℕ → ℝ) (β σ A : ℝ) (L : ℕ) : Prop :=
  ∀ {s n : ℕ}, 0 < n → s+n ≤ L → deficit μ X s n ≤
    A * ((n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2))

theorem at_stop {n : ℕ} (hn : 0 < n) (hb : 0 < β) (hu : σ < 1)
    (hstop : 2 * σ / 3 * log n ≤ log β) :
    (n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2) ≤
      exp (-log n/2) + exp (-log n/6) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [rpow_def_of_pos hn', rpow_def_of_pos hn',
    show β⁻¹ = exp (-log β) by rw [exp_neg, exp_log hb], ← exp_add]
  apply add_le_add
  · exact le_of_eq (congrArg exp (by ring))
  · rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hu.le ht]

theorem sum_scales {L : ℕ} {T : ℝ}
    (hp : Pairs μ X β σ τ C L) (hend : Ends μ X β σ A L)
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (ha : 0 < A) (hb : 1 ≤ β)
    (hb' : 12 * T ≤ log β)
    (hT : ∀ t ≥ T, Ready σ τ t ∧
      A * (exp (-t/2) + exp (-t/6)) + reserve σ C t ≤ ε)
    {n s : ℕ} (hn : 0 < n) (he : s+n ≤ L) (hbase : T ≤ log n) :
    deficit μ X s n + reserve σ C (log n) ≤ ε := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨hr, hsmall⟩ := hT _ hbase
    rcases le_total (2 * σ / 3 * log n) (log β) with hstop | hlarge
    · refine le_trans (add_le_add (le_trans (hend hn he) ?_) le_rfl) hsmall
      exact mul_le_mul_of_nonneg_left (at_stop hn (by linarith) hu hstop) ha.le
    obtain ⟨a,m,he',hm,hmn,hl,hh,hcost⟩ := descent hp hx hs hu hτ hC hb hn he hr hlarge
    have ht : 0 < log n := by linarith [hr.one]
    have hm' : T ≤ log m := by nlinarith [mul_lt_mul_of_pos_right hu ht]
    have hm'' : 0 < log m := by linarith
    have hind := ih m hmn hm he' hm'
    linarith [pay hs hu ht hm'' hh C]

/-- A common pair of thresholds, independent of the law of the
replicas and the boundary convention. -/
theorem joint (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (ha : 0 < A) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, ∀ β ≥ B, ∀ L ≥ N, 0 < L →
      ∀ {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (ν : Measure S) [IsProbabilityMeasure ν] (Y : S → ℕ → ℝ),
        (∀ ω i, i < L → |Y ω i| = 1) → Pairs ν Y β σ τ C L → Ends ν Y β σ A L →
        deficit ν Y 0 L ≤ ε := by
  have hlim := (terminal_small A).add (reserve_small σ C)
  rw [zero_add] at hlim
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((ready_eventually hu τ).and (hlim.eventually (ge_mem_nhds he)))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop T))
  refine ⟨max 1 (exp (12*T)), le_max_left _ _, N, ?_⟩
  intro β hb L hL hpos S _ _ _ ν _ Y hx hp hend
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
  have hlog := (le_log_iff_exp_le (show 0 < β by linarith)).mpr hb₂
  exact (le_add_of_nonneg_right (reserve_nn hs hu C _)).trans
    (sum_scales hp hend hx hs hu hτ hC ha hb₁ hlog hT hpos (Nat.zero_add L).le (hN L hL))

end
end FVStep

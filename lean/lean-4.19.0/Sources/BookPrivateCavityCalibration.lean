module

public import BookPrivateCavityBridge
public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.BookPrivateCavity

open Set Filter
open scoped BigOperators Topology
open JSP960.BookJointSurvival

variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem tape_law_calibrated (C : Catalog (E := E) (T := T))
    (hi : ∀ e a, a ∈ C.offers e →
      a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {D r δ B P : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • (C.toPrivateIncidence hi).transition D)‖ ≤ P)
    (hCount : ∀ e, ((C.offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - ((C.offers e).card : ℝ)/D| ≤ δ)
    (hSmall : P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r) :
    ∃ q : E → ℝ,
      (∀ e, Filter.Tendsto (fun n => (C.privateTapeLaw n e none)
        {x | C.tapeSurvives n e none 1 x}) Filter.atTop (nhds (ENNReal.ofReal (q e)))) ∧
      (∀ e, |q e / benchmark D 1 - 1| ≤ 2 * r) := by
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C (B := B * D)
    (mul_nonneg hB hD.le) (fun e => (div_le_iff₀ hD).mp (hCount e))
  refine ⟨fun e => C.survive (extendMap M) e 1, ?_, ?_⟩
  · intro e
    simpa [Catalog.privateOffers, Catalog.survive] using
      tape_survival_tendsto_cavity C M hM e none 1 (by norm_num : (1:ℝ) ∈ Icc 0 1)
  · intro e
    have hs := normalizedFinalTime_pos hD
    have hh := true_cavity_logtime_stable C hi hchild M hM hV hD hr0 hr hδ hB hP
      hE hCount hForce hSmall (normalizedFinalTime D) ⟨hs.le, le_rfl⟩
    exact terminal_cavity_calibration C M hM hV hchild e hD (by linarith)
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans hSmall.le))

theorem private_product_error {I : Type*} (J : Finset I)
    (q : I → ℝ) {Q ε : ℝ} (hQ : 0 < Q)
    (hq : ∀ i ∈ J, 0 < q i)
    (h : ∀ i ∈ J, |Real.log (q i / Q)| ≤ ε)
    (hsmall : (J.card : ℝ) * ε ≤ 1) :
    |(∏ i ∈ J, q i) / Q ^ J.card - 1| ≤ 2 * ((J.card : ℝ) * ε) := by
  classical
  have hz : |∑ i ∈ J, Real.log (q i / Q)| ≤ (J.card : ℝ) * ε := by
    calc
      _ ≤ ∑ i ∈ J, |Real.log (q i / Q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ J, ε := Finset.sum_le_sum h
      _ = _ := by simp
  have hp : (∏ i ∈ J, q i) / Q ^ J.card = Real.exp (∑ i ∈ J, Real.log (q i / Q)) := by
    rw [Real.exp_sum, ← Finset.prod_const (s := J) Q, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Real.exp_log (div_pos (hq i hi) hQ)]
  rw [hp]
  have he := Real.exp_bound (hz.trans hsmall) (n := 1) (by norm_num)
  norm_num [Finset.sum_range_succ] at he
  linarith

theorem cavity_seed_log_ratio (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) {D : ℝ} (hD : 0 < D) :
    Real.log (C.survive (extendMap M) e 1 / benchmark D 1) =
      incZ C M D (normalizedFinalTime D) e := by
  rw [Real.log_div (extendMap_survive_positive C M hM hV hchild e 1).ne'
    (benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)).ne']
  simp only [incZ, Catalog.logRatio, thinTime_final hD]
  simp only [
    benchmark_eq_exp (show 0 < 1 + 2 * D * 1 by linarith),
    Real.log_exp, mul_one, normalizedFinalTime]
  ring

theorem cavity_seed_product (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {I : Type*} (J : Finset I) (e : I → E) {D ε : ℝ} (hD : 0 < D)
    (he : ‖incZ C M D (normalizedFinalTime D)‖ ≤ ε)
    (hsmall : (J.card : ℝ) * ε ≤ 1) :
    |(∏ i ∈ J, C.survive (extendMap M) (e i) 1) / benchmark D 1 ^ J.card - 1|
      ≤ 2 * ((J.card : ℝ) * ε) := by
  apply private_product_error _ _ (benchmark_pos hD.le (by norm_num)) _ _ hsmall
  · intro i _
    exact extendMap_survive_positive C M hM hV hchild (e i) 1
  · intro i _
    rw [cavity_seed_log_ratio C M hM hV hchild (e i) hD, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans he

end JSP960.BookPrivateCavity


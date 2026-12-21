module

public import BookPrivateCavityCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set
open scoped BigOperators

variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem depthHit_limit_error (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {B : ℝ} (hnB : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) (n : ℕ) :
    ∀ e a t, t ∈ Icc (0 : ℝ) 1 →
      |extendMap M e a t - C.depthHit n e a t| ≤
        (2 * B) ^ n * t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  induction n with
  | zero =>
    intro e a t ht
    have hb := limitHit_bounds C M hM ⟨t,ht⟩ e a
    simpa [show C.depthHit 0 e a t = 0 from rfl, abs_of_nonneg hb.1] using hb.2
  | succ n ih =>
    intro e a t ht
    let delta (x : ℝ) : ℝ := (2 * B)^n * x^(n+1) / (Nat.factorial (n+1) : ℝ)
    let ff (x : ℝ) := C.omit (extendMap M) (C.left e a) a x *
      C.omit (extendMap M) (C.right e a) a x
    let gg (x : ℝ) := C.omit (C.depthHit n) (C.left e a) a x *
      C.omit (C.depthHit n) (C.right e a) a x
    have hcc (j : ℕ) (b : E) := continuous_omit C _ (depthHit_continuous C j) b a
    have hcm (b : E) := continuous_omit C _ (continuous_extendMap M) b a
    have hcff : Continuous ff := (hcm _).mul (hcm _)
    have hcgg : Continuous gg := (hcc _ _).mul (hcc _ _)
    have hcdelta : Continuous delta := by unfold delta; fun_prop
    rw [hV e a t ht]
    change |(∫ x in (0 : ℝ)..t, ff x) - ∫ x in (0 : ℝ)..t, gg x| ≤ _
    rw [← integral_sub (hcff.intervalIntegrable _ _) (hcgg.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ x in (0 : ℝ)..t, |ff x - gg x| := by
        simpa [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f := fun x => ff x - gg x) ht.1)
      _ ≤ ∫ x in (0 : ℝ)..t, 2 * B * delta x := by
        apply integral_mono_on ht.1
          ((hcff.sub hcgg).abs.intervalIntegrable _ _) ((continuous_const.mul hcdelta).intervalIntegrable _ _)
        intro x hx
        have hxt : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
        have hb (m : ℕ) (e : E) (a : T) : 0 ≤ C.depthHit m e a x ∧ C.depthHit m e a x ≤ 1 := by
          have hh := depthHit_bounds C m e a x hxt
          exact ⟨hh.1, hh.2.trans hxt.2⟩
        apply paired_lipschitz _ _ _ _ _ _ (by dsimp [delta]; exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx.1 _)) (Nat.cast_nonneg _)) hB
          (fun e a => let h := limitHit_bounds C M hM ⟨x,hxt⟩ e a; ⟨h.1,h.2.trans hxt.2⟩) (hb n) _ e a
        intro e a
        exact ih e a x hxt
      _ = _ := by
        calc
          _ = ∫ x in (0 : ℝ)..t, ((2*B)^(n+1) / (Nat.factorial (n+1) : ℝ)) * x^(n+1) := by
            apply integral_congr
            intro x _
            unfold delta
            rw [pow_succ]
            ring
          _ = _ := by
            rw [intervalIntegral.integral_const_mul, integral_nat_monomial, Nat.factorial_succ (n+1), Nat.cast_mul]
            push_cast
            have hn : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
            have hf : (Nat.factorial (n+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+1)).ne'
            field_simp [hn, hf]



/-- Finite-depth independent-clock probability error at the actual root. -/
theorem private_tape_truncation_error (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B)
    (n : ℕ) (e : E) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |C.survive (extendMap M) e t -
      ((C.privateTapeLaw n e none) {x | C.tapeSurvives n e none t x}).toReal| ≤
        ((C.offers e).card : ℝ) * ((2 * B)^n * t^(n+1) / (Nat.factorial (n+1) : ℝ)) := by
  rw [tape_survival_root C n e t ht, ENNReal.toReal_ofReal]
  · unfold Catalog.survive
    refine (abs_prod_sub_prod_le _ _ _ ?_ ?_).trans ?_
    · intro a _
      have h := limitHit_bounds C M hM ⟨t,ht⟩ e a
      constructor <;> linarith [ht.2]
    · intro a _
      have h := depthHit_bounds C n e a t ht
      constructor <;> linarith [ht.2]
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro a _
      rw [show 1 - extendMap M e a t - (1 - C.depthHit n e a t) =
        -(extendMap M e a t - C.depthHit n e a t) by ring, abs_neg]
      exact depthHit_limit_error C M hM hV hB₀ hB n e a t ht
  · exact Finset.prod_nonneg fun a _ => sub_nonneg.mpr ((depthHit_bounds C n e a t ht).2.trans ht.2)

end JSP960.BookPrivateCavity


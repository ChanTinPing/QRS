module

public import TrueFourCycleEffectiveNonautonomousDyson
@[expose] public section

/-! Absolute factorial bound for a genuinely time-ordered effective
Dyson tail. It uses the remaining interval at every continuation
and works for both multiplication orders. Long-path unsigned tails
are removed before applying signed long-arm cancellations. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem ordered_monomial_integral (k : ℕ) (a t : ℝ) :
    (∫ x in a..t, (x-a)^k) = (t-a)^(k+1)/(k+1 : ℕ) := by
  let G (x : ℝ) := (x-a)^(k+1)/(k+1 : ℕ)
  have hd (x : ℝ) : HasDerivAt G ((x-a)^k) x := by
    have h := (((hasDerivAt_id x).sub_const a).pow (k+1)).div_const ((k+1 : ℕ) : ℝ)
    convert h using 1
    · funext y
      rfl
    · simp only [id_eq,Nat.add_sub_cancel,mul_one]
      have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]
  have hc : Continuous (fun x : ℝ => (x-a)^k) := (continuous_id.sub continuous_const).pow _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a t)]
  simp [G]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem ordered_link_dyson_factorial
    (right : Bool) (a S : ℝ) (F f : ℝ → A)
    (hF : Continuous F) (hf : Continuous f)
    {L C : ℝ} (hL : 0 ≤ L)
    (hFt : ∀ t ∈ Icc a S, ‖F t‖ ≤ L) (hft : ∀ t ∈ Icc a S, ‖f t‖ ≤ C)
    (k : ℕ) : ∀ t ∈ Icc a S,
      ‖orderedLinkDyson right a F f k t‖ ≤
        C*L^k*(t-a)^k/(k.factorial : ℝ) := by
  induction k with
  | zero => simpa [orderedLinkDyson] using hft
  | succ k ih =>
    intro t ht
    let g := orderedLinkDyson right a F f k
    let J (x : ℝ) := if right then -(g x*F x) else -(F x*g x)
    let p (x : ℝ) := (C*L^(k+1)/(k.factorial : ℝ))*(x-a)^k
    have hg : Continuous g := orderedLinkDyson_continuous right a F f hF hf k
    have hJ : Continuous J := by
      cases right
      · exact (hF.mul hg).neg
      · exact (hg.mul hF).neg
    have hp : Continuous p := continuous_const.mul ((continuous_id.sub continuous_const).pow _)
    have hB (x : ℝ) (hx : x ∈ Icc a t) : ‖J x‖ ≤ p x := by
      have hx' : x ∈ Icc a S := ⟨hx.1,hx.2.trans ht.2⟩
      have hNorm : ‖J x‖ ≤ ‖F x‖*‖g x‖ := by
        cases right
        · simpa only [J,Bool.false_eq_true,ite_false,norm_neg] using norm_mul_le (F x) (g x)
        · simpa only [J,ite_true,norm_neg,mul_comm] using norm_mul_le (g x) (F x)
      calc
        _ ≤ L*(C*L^k*(x-a)^k/(k.factorial : ℝ)) :=
          hNorm.trans (mul_le_mul (hFt x hx') (ih x hx') (norm_nonneg _) hL)
        _ = _ := by dsimp [p]; rw [pow_succ]; ring
    change ‖∫ x in a..t, J x‖ ≤ _
    calc
      _ ≤ ∫ x in a..t, ‖J x‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ x in a..t, p x := intervalIntegral.integral_mono_on ht.1
        (hJ.norm.intervalIntegrable a t) (hp.intervalIntegrable a t) hB
      _ = _ := by
        change (∫ x in a..t, (C*L^(k+1)/(k.factorial : ℝ))*(x-a)^k) = _
        rw [intervalIntegral.integral_const_mul,ordered_monomial_integral,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        have hk : ((k:ℝ)+1) ≠ 0 := by positivity
        have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
        field_simp [hk,hfac]

end
end JSP960.TrueFourCycle

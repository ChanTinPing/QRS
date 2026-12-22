module

public import TrueFourCycleNativeLateOrdinaryChart
public import TrueFourCycleNativeLateGlobalSeries
@[expose] public section

/-! Uniform numerical price of an ordinary tetra exterior chart.
At most 20 marked old endpoints cost at most 440 skipped old
rows, and the single deep spine loses at most three. Thus an
arbitrary actual paid depth is dominated by one common scalar
depending only on the old size and the suffix length. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped ENNReal
noncomputable section

theorem tetra_exterior_fixed_payment_depth
    (m b s old l w : ℕ)
    (hM : m≤20) (hB : b≤old+2*m+m^2) (hS : s≤w-(l-1)) :
    b+s-443≤old+(deepPrivateSlots l w).card := by
  have hQ := deep_private_slots_pay_all_but_three_suffix_positions l w
  have hm : 2*m+m^2≤440 := by
    have h₁ : m^2≤20^2 := Nat.pow_le_pow_left hM _
    omega
  omega

theorem factorial_payment_from_lower_depth
    {x : ℝ} (hx : 0≤x) {d r : ℕ} (h : r≤d) :
    x^d/(d.factorial:ℝ) ≤ (x^r/(r.factorial:ℝ))*Real.exp x := by
  let j := d-r
  have hJ : d=r+j := by dsimp [j]; omega
  have hFac : (r.factorial:ℝ)*(j.factorial:ℝ)≤(d.factorial:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (hJ ▸ Nat.factorial_mul_factorial_dvd_factorial_add r j)
  calc
    _ ≤ x^d/((r.factorial:ℝ)*(j.factorial:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hFac
    _ = x^r/(r.factorial:ℝ)*(x^j/(j.factorial:ℝ)) := by
      rw [hJ,pow_add,mul_div_mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ hx j) (by positivity)

set_option maxHeartbeats 7000000 in
theorem tetra_ordinary_chart_price_toReal
    (j m A K b s : ℕ) (α : ℝ) (hα : 0≤α) (hα₁ : α≤1)
    (hj : j≤6) (hm : m≤20) (hPay : b+s-443≤A+K)
    (x : ℝ≥0∞) (hx : x≤((j:ℝ≥0∞)^m)*(((m:ℝ≥0∞)+1)^(A+K)*
        (((4:ℝ≥0∞)^A*(16:ℝ≥0∞)^K)*
          ((ENNReal.ofReal α)^(A+K)*(((A+K).factorial:ℕ):ℝ≥0∞)⁻¹)))) :
    let r := b+s-443
    x.toReal ≤ (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^r/(r.factorial:ℝ)) := by
  intro r
  let d := A+K
  have hE : ((j:ℝ≥0∞)^m)*(((m:ℝ≥0∞)+1)^d*
       (((4:ℝ≥0∞)^A*(16:ℝ≥0∞)^K)*
        ((ENNReal.ofReal α)^d*((d.factorial:ℕ):ℝ≥0∞)⁻¹))) ≠⊤ := by
    have hn (k : ℕ) : (k:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top k
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (hn j)) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hn m,ENNReal.one_ne_top⟩))
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hn 4)) (ENNReal.pow_ne_top (hn 16)))
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_)))
    simp [Nat.factorial_ne_zero]
  have hN := ENNReal.toReal_mono hE hx
  have hPhase : (j:ℝ)^m≤(6:ℝ)^20 := by
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj) _).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hChains : ((m:ℝ)+1)^d≤(21:ℝ)^d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1) _
  have hPrice : (4:ℝ)^A*(16:ℝ)^K≤(16:ℝ)^d := by
    rw [show d=A+K from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hN' : x.toReal≤(j:ℝ)^m*(((m:ℝ)+1)^d*
      ((4:ℝ)^A*(16:ℝ)^K*(α^d/(d.factorial:ℝ)))) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,ENNReal.toReal_one,
      ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hα,div_eq_mul_inv] using hN
  have hMajor : x.toReal≤(6:ℝ)^20*((336*α)^d/(d.factorial:ℝ)) := by
    refine hN'.trans ?_
    rw [mul_pow,show (336:ℝ)=21*16 by norm_num,mul_pow]
    -- Arrange the scalar products before using the component-wise bounds.
    rw [show (6:ℝ)^20*((21:ℝ)^d*(16:ℝ)^d*α^d/(d.factorial:ℝ)) =
      (6:ℝ)^20*((21:ℝ)^d*((16:ℝ)^d*(α^d/(d.factorial:ℝ)))) by ring]
    exact mul_le_mul hPhase (mul_le_mul hChains
      (mul_le_mul_of_nonneg_right hPrice (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)
  have hX : 0≤336*α := by positivity
  have hShrink := factorial_payment_from_lower_depth hX hPay
  have hE' : Real.exp (336*α)≤Real.exp 336 := Real.exp_le_exp.mpr (by linarith)
  have hR : r≤b+s := Nat.sub_le ..
  calc
    _ ≤ (6:ℝ)^20*(((336*α)^r/(r.factorial:ℝ))*Real.exp (336*α)) :=
      hMajor.trans (mul_le_mul_of_nonneg_left hShrink (by positivity))
    _ = (6:ℝ)^20*Real.exp (336*α)*(336:ℝ)^r*(α^r/(r.factorial:ℝ)) := by
      rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hE' (by positivity))
        (pow_le_pow_right₀ (by norm_num) hR) (by positivity) (by positivity)

end
end JSP960.TrueFourCycle

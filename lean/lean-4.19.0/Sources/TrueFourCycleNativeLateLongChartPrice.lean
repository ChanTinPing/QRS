module

public import TrueFourCycleNativeLateLongChronologies
public import TrueFourCycleNativeLateLongPlanCodec
public import TrueFourCycleNativeLateTetraExteriorPrice
@[expose] public section

/-! The same uniform price works even as an individual stopped
tape chooses its paid marks, and hence its dimension. The
dimension is determined by its finite plan before integrating
the fixed chamber. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxRecDepth 4096

theorem long_chamber_price_after_bounded_missing_marks
    (m L b s : ℕ) (α : ℝ) (hα : 0≤α) (hα₁ : α≤1)
    (hPaid : L+b+s-557≤m) :
    let r := L+b+s-557
    ((464:ℝ)^m*α^m/(m.factorial:ℝ)) ≤
      Real.exp 464*(464:ℝ)^(L+b+s)*(α^r/(r.factorial:ℝ)) := by
  intro r
  have hX : 0≤464*α := by positivity
  have h := factorial_payment_from_lower_depth hX hPaid
  have hE : Real.exp (464*α)≤Real.exp 464 := Real.exp_le_exp.mpr (by linarith)
  have hR : r≤L+b+s := Nat.sub_le _ _
  calc
    _ = (464*α)^m/(m.factorial:ℝ) := by rw [mul_pow]
    _ ≤ ((464*α)^r/(r.factorial:ℝ))*Real.exp (464*α) := h
    _ = (Real.exp (464*α)*(464:ℝ)^r)*(α^r/(r.factorial:ℝ)) := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hE (pow_le_pow_right₀ (by norm_num) hR) (by positivity) (by positivity)) (by positivity)

theorem long_chamber_product_toReal
    (m O F M : ℕ) (hM : M≤20) (hT : m=O+F) (α : ℝ) (hα : 0≤α)
    (u : ℝ≥0∞)
    (h : u≤(9+(M:ℝ≥0∞))^m*((4:ℝ≥0∞)^O*(16:ℝ≥0∞)^F)*
      ((ENNReal.ofReal α)^m*((m.factorial:ℝ≥0∞))⁻¹)) :
    u.toReal≤(464:ℝ)^m*α^m/(m.factorial:ℝ) := by
  have hFin : (9+(M:ℝ≥0∞))^m*((4:ℝ≥0∞)^O*(16:ℝ≥0∞)^F)*
      ((ENNReal.ofReal α)^m*((m.factorial:ℝ≥0∞))⁻¹)≠⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.natCast_ne_top _⟩))
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num)))
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (by simp [ENNReal.inv_ne_top,Nat.factorial_ne_zero])
  have hR := ENNReal.toReal_mono hFin h
  have hR' : u.toReal≤(9+(M:ℝ))^m*((4:ℝ)^O*(16:ℝ)^F)*
      (α^m*((m.factorial:ℝ))⁻¹) := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      ENNReal.toReal_inv,ENNReal.toReal_add (by norm_num : (9:ℝ≥0∞)≠⊤)
        (ENNReal.natCast_ne_top M),ENNReal.toReal_ofReal hα,ENNReal.toReal_ofNat] using hR
  have hPrice : (4:ℝ)^O*(16:ℝ)^F≤(16:ℝ)^m := by
    rw [hT,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hOrd : (9+(M:ℝ))^m≤(29:ℝ)^m :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 9+M≤29 by omega)) _
  refine hR'.trans ?_
  rw [show (464:ℝ)=29*16 by norm_num,mul_pow,div_eq_mul_inv,mul_assoc _ (α^m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hOrd hPrice (by positivity) (by positivity)) (by positivity)

theorem measure_long_paid_cover_uniform_over_variable_dimensions
    {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)
    (event : Set X) (cell : I→Set X)
    (hCover : ∀ x∈event,∃ j,x∈cell j)
    (m : I→ℕ) (L b s : ℕ) (α : ℝ) (hα : 0≤α) (hα₁ : α≤1)
    (hPaid : ∀ j,L+b+s-557≤m j)
    (hCell : ∀ j,μ (cell j)≤ENNReal.ofReal ((464:ℝ)^(m j)*α^(m j)/((m j).factorial:ℝ))) :
    let r := L+b+s-557
    μ event≤(Fintype.card I:ℝ≥0∞)*ENNReal.ofReal
      (Real.exp 464*(464:ℝ)^(L+b+s)*(α^r/(r.factorial:ℝ))) := by
  intro r
  have hSub : event⊆⋃ j,cell j := fun x hx=>Set.mem_iUnion.mpr (hCover x hx)
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hEach (j : I) := (hCell j).trans (ENNReal.ofReal_le_ofReal
    (long_chamber_price_after_bounded_missing_marks (m j) L b s α hα hα₁ (hPaid j)))
  exact (Finset.sum_le_sum (fun j _=>hEach j)).trans (by simp [r,nsmul_eq_mul])

end
end JSP960.TrueFourCycle


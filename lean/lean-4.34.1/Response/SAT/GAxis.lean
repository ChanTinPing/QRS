module

public import Response.SAT.GFull
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
abbrev Domain := Set.Ioc (0:ℝ) 1 × Set.Ico (0:ℝ) 1
def u (i : Domain) := i.1.val
def v (i : Domain) := i.2.val
def denom (i j : Domain) := 1-(1-u i)*(1-u j)
def axis (ρ : Law) (t : ℝ) := ∫ a, a.val/(1-t*a.val) ∂ρ.toMeasure
def total (ρ : Law) := ∫ a, (1-a.val)⁻¹ ∂ρ.toMeasure
def core (ρ : Law) (i j : Domain) := 2 / denom i j ^ 3 * axis ρ (v i*v j)
def K (ρ : Law) (w : Domain → ℝ) (i j : Domain) := core ρ i j/(w i*w j)

variable {ρ : Law} {t : ℝ} {w : Domain → ℝ}

theorem axis_bounds (h : Regular ρ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    0 ≤ axis ρ t ∧ axis ρ t ≤ total ρ := by
  have he (a : UnitInterval) : 0 < 1-t*a.val := sub_pos.mpr
    ((mul_le_of_le_one_right ht.1 a.property.2).trans_lt ht.2)
  constructor
  · exact integral_nonneg (fun a => div_nonneg a.property.1 (he a).le)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun a =>
    div_nonneg a.property.1 (he a).le) h.2
  filter_upwards [h.1] with a ha
  rw [← one_div]
  exact div_le_div₀ zero_le_one a.property.2 (sub_pos.mpr ha)
    (sub_le_sub_left (mul_le_of_le_one_left a.property.1 ht.2.le) _)

theorem axis_series (h : Regular ρ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun n => Green.coeffs ρ n * t^n) (axis ρ t) := by
  have hs : ∀ᵐ a ∂ρ.toMeasure, HasSum (fun n : ℕ => a.val^n) ((1-a.val)⁻¹) :=
    h.1.mono fun a ha => hasSum_geometric_of_lt_one a.property.1 ha
  have he : HasSum (fun n : ℕ => ∫ a, a.val*(t*a.val)^n ∂ρ.toMeasure) (axis ρ t) := by
    apply hasSum_integral_of_dominated_convergence (fun n a => a.val^n)
    · intro i
      exact (show Continuous (fun a : UnitInterval => a.val*(t*a.val)^i) by
        fun_prop).aestronglyMeasurable
    · intro i
      filter_upwards with a
      have hh := mul_nonneg ht.1 a.property.1
      rw [Real.norm_of_nonneg (mul_nonneg a.property.1 (pow_nonneg hh _))]
      exact (mul_le_of_le_one_left (pow_nonneg hh _) a.property.2).trans
        (pow_le_pow_left₀ hh (mul_le_of_le_one_left a.property.1 ht.2.le) _)
    · exact hs.mono fun _ ha => ha.summable
    · exact h.2.congr (hs.mono fun _ ha => ha.tsum_eq.symm)
    filter_upwards with a
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (mul_nonneg ht.1 a.property.1)
      ((mul_le_of_le_one_right ht.1 a.property.2).trans_lt ht.2)).mul_left _
  apply he.congr_fun
  intro n
  unfold Green.coeffs Shape.prior
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with a
  rw [pow_succ,mul_pow]
  ring

def size (n : ℕ) := ((n:ℝ)+2)*(n+1)
theorem cube_series (ht : t ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun n => size n * t^n) (2/(1-t)^3) := by
  have hh := hasSum_choose_mul_geometric_of_norm_lt_one 2 (show ‖t‖ < 1 by
    rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  rw [show (2:ℝ)/(1-t)^3 = 2*(1/(1-t)^(2+1)) by ring]
  apply (hh.mul_left 2).congr_fun
  intro n
  have hc : 2*Nat.choose (n+2) 2 = (n+2)*(n+1) := by
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq (n+1) 1).symm
  have hj : 2*(Nat.choose (n+2) 2:ℝ) = ((n:ℝ)+2)*(n+1) := by exact_mod_cast hc
  rw [← mul_assoc,hj,size]

end Response.SAT.Frame

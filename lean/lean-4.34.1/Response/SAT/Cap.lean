module

public import Response.SAT.Inverse
public import Response.SAT.Deriv
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation

abbrev Index := ℕ × ℕ
def cover (ρ : Law) (i : Index) :=
  coeff i.1 * ∫ x, (1-x.val)^i.2 ∂ρ.toMeasure

theorem safe.cover_sum {ρ : Law} (h : safe ρ) :
    HasSum (cover ρ) (inverseMean ρ) := by
  have ha : ∀ᵐ x ∂ρ.toMeasure, (1:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧
      0 ≤ 1-x.val ∧ 1-x.val ≤ 1-x.val ∧ 1-x.val < 1 := by
    filter_upwards [h.1] with x hx
    exact ⟨by simp,sub_nonneg.mpr x.property.2,le_rfl,sub_lt_self _ hx⟩
  have hh : Integrable (fun x => (1-(1-x.val))⁻¹) ρ.toMeasure := by
    simpa only [sub_sub_cancel] using! h.2
  have he := integrated (z := fun _ => 1) (u := fun x => 1-x.val) measurable_const
    (by fun_prop) ha hh
  simpa only [cover,point,one_pow,mul_one,integral_const_mul,inverseMean,reciprocal,
    adjusted,logCost,sub_self,zero_mul,zero_add,one_div,sub_sub_cancel] using! he

theorem fail_unit (μ : ChannelLaw) (s t : ℕ) : fail μ s t ∈ Set.Icc (0:ℝ) 1 := by
  have h (x : UnitInterval) (j : ℕ) : (1-x.val)^j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr x.property.2) _,
     pow_le_one₀ (sub_nonneg.mpr x.property.2) (sub_le_self _ x.property.1)⟩
  constructor
  · exact integral_nonneg fun p => mul_nonneg (h p.2 s).1 (h p.1 t).1
  have hc : Continuous (fun x : Input => (1-x.2.val)^s * (1-x.1.val)^t) := by fun_prop
  apply (integral_mono (compact_int hc) (integrable_const (1:ℝ)) _).trans (by simp)
  intro p
  exact (mul_le_of_le_one_right (h p.2 s).1 (h p.1 t).2).trans (h p.2 s).2

theorem Calibrated.cover_le {ρ : Law} {μ : ChannelLaw} (h : Calibrated ρ μ) (i : Index) :
    coeff i.1 * fail μ (i.1+2) i.2 ≤ cover ρ i := by
  apply mul_le_mul_of_nonneg_left _ (by unfold coeff; positivity)
  have hg : Continuous (fun x : UnitInterval => (1-x.val)^i.2) := by fun_prop
  rw [← (h _ hg).1]
  have hc : Continuous (fun x : Input => (1-x.2.val)^(i.1+2) * (1-x.1.val)^i.2) := by fun_prop
  apply integral_mono (compact_int hc) (compact_int (show Continuous
    (fun x : Input => (1-x.1.val)^i.2) by fun_prop))
  intro p
  exact mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr p.1.property.2) _)
    (pow_le_one₀ (sub_nonneg.mpr p.2.property.2) (sub_le_self _ p.2.property.1))
end Response.SAT

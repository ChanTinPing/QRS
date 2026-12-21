module

public import SATReverseOriginResponse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! True analytic origin control consumes separate endpoint laws:
positive slot can survive at zero, negative slot cannot. The bound is
integrated using only ordinary inverse-gap moments of the sibling. -/
noncomputable section
open scoped Topology ENNReal
open Filter Set MeasureTheory
namespace Response.SATModel.ReverseReport

structure OriginEnvironment (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  U : Ω → ℝ
  V : Ω → ℝ
  C : Ω → ℝ
  b : Ω → ℝ
  mem : ∀ᵐ z ∂law,U z ∈ Icc 0 1 ∧ V z ∈ Ico 0 1 ∧ b z ∈ Ico 0 1 ∧ C z = 1-U z-V z ∧ 0<C z
  measU : Measurable U
  measV : Measurable V
  measC : Measurable C
  measB : Measurable b
  i3 : Integrable (fun z => ((1-b z)⁻¹)^3) law
  i4 : Integrable (fun z => ((1-b z)⁻¹)^4) law

namespace OriginEnvironment
variable {Ω : Type*} [MeasurableSpace Ω] (E : OriginEnvironment Ω)

def localRead (x : ℝ) (z : Ω) : ℝ :=
  positiveOrigin (E.U z) (E.V z) (E.C z) (E.b z) x + negativeOrigin (E.V z) (E.b z) x

def read (x : ℝ) : ℝ := ∫ z,E.localRead x z ∂E.law

def atom (z : Ω) : ℝ := if E.U z=0 then E.b z*(1-E.V z) else 0

theorem local_measurable (x : ℝ) : Measurable (E.localRead x) := by
  have hU := E.measU
  have hV := E.measV
  have hC := E.measC
  have hb := E.measB
  unfold localRead positiveOrigin negativeOrigin markN
  fun_prop

theorem local_nonneg (x : ℝ) (hx : x ∈ Ioc 0 1) :
    ∀ᵐ z ∂E.law, 0 ≤ E.localRead x z := by
  filter_upwards [E.mem] with z ⟨hu,hv,hb,_,hc⟩
  have hn : 0 < markN x (E.b z) (E.V z) :=
    (sub_pos.mpr hb.2).trans_le (markN_floor ⟨hx.1.le,hx.2⟩ hb ⟨hv.1,hv.2.le⟩)
  have hM : 0 ≤ 1-x*E.b z :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 hx.2).trans hb.2.le)
  unfold localRead positiveOrigin negativeOrigin
  exact add_nonneg (div_nonneg (sq_nonneg _) (div_nonneg
      (add_nonneg hu.1 (mul_nonneg (mul_nonneg hx.1.le hb.1) hc.le)) hn.le))
    (div_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hM hv.1) hn.le))

theorem dominates_scaled (x : ℝ) (hx : x ∈ Ioc 0 1) :
    ∀ᵐ z ∂E.law, ‖x*E.localRead x z‖ ≤ ((1-E.b z)⁻¹)^3+((1-E.b z)⁻¹)^4 := by
  filter_upwards [E.mem,E.local_nonneg x hx] with z ⟨hu,hv,hb,hEq,hc⟩ h0
  have h1 := positiveOrigin_scaled_le hu hv hb hx hEq hc
  have h2 := negativeOrigin_le ⟨hv.1,hv.2.le⟩ hb ⟨hx.1.le,hx.2⟩
  have h2' := mul_le_mul_of_nonneg_left h2 hx.1.le
  have hB : (E.b z)^2 ≤ 1 := pow_le_one₀ hb.1 hb.2.le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1.le h0),localRead,mul_add]
  refine add_le_add (h1.trans ?_) (h2'.trans ?_)
  · rw [inv_pow,← one_div]
    exact div_le_div_of_nonneg_right hb.2.le (pow_nonneg (sub_nonneg.mpr hb.2.le) _)
  · rw [inv_pow,← one_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hx.2 |>.trans hB)
      (pow_nonneg (sub_nonneg.mpr hb.2.le) _)

theorem read_scaled_limit :
    Tendsto (fun x => x*E.read x) (𝓝[>] (0:ℝ)) (𝓝 (∫ z,E.atom z ∂E.law)) := by
  have h : Tendsto (fun x => ∫ z,x*E.localRead x z ∂E.law) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z,E.atom z ∂E.law)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => ((1-E.b z)⁻¹)^3+((1-E.b z)⁻¹)^4)
      (Eventually.of_forall fun x => ((E.local_measurable x).const_mul x).aestronglyMeasurable)
      _ (E.i3.add E.i4)
    · filter_upwards [E.mem] with z ⟨_,hv,hb,hC,_⟩
      simpa only [localRead,mul_add,atom,add_zero] using
        ((positiveOrigin_scaled_limit hv hb hC).add (negativeOrigin_scaled_limit ⟨hv.1,hv.2.le⟩ hb))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
      exact E.dominates_scaled x ⟨hx.1,hx.2.le⟩
  simpa only [read,integral_const_mul] using h

theorem read_integrable (x : ℝ) (hx : x ∈ Ioc 0 1) :
    Integrable (E.localRead x) E.law := by
  have he := (E.i3.add E.i4).mono' ((E.local_measurable x).const_mul x).aestronglyMeasurable
    (E.dominates_scaled x hx)
  have hm := he.const_mul x⁻¹
  convert hm using 1
  funext z
  change _ = x⁻¹*(x*E.localRead x z)
  rw [← mul_assoc,inv_mul_cancel₀ hx.1.ne',one_mul]

theorem read_away_bound {d x : ℝ} (hd : 0<d) (hx : x ∈ Ioc 0 1) (hxd : d≤x) :
    E.read x ≤ d⁻¹*(∫ z,((1-E.b z)⁻¹)^3+((1-E.b z)⁻¹)^4 ∂E.law) := by
  let B := fun z => ((1-E.b z)⁻¹)^3+((1-E.b z)⁻¹)^4
  have hb (z : Ω) (hz : E.b z∈Ico 0 1) : 0≤B z :=
    add_nonneg (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hz.2.le)) _)
      (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hz.2.le)) _)
  have h : ∀ᵐ z ∂E.law,E.localRead x z≤d⁻¹*B z := by
    filter_upwards [E.mem,E.dominates_scaled x hx,E.local_nonneg x hx] with z hM ht h0
    have hz := hM.2.2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1.le h0)] at ht
    have he := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hx.1.le)
    rw [← mul_assoc,inv_mul_cancel₀ hx.1.ne',one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hd hxd) (hb z hz))
  have hi := integral_mono_ae (E.read_integrable x hx) ((E.i3.add E.i4).const_mul _) h
  rw [integral_const_mul] at hi
  exact hi

end OriginEnvironment
#print axioms OriginEnvironment.read_scaled_limit
#print axioms OriginEnvironment.read_away_bound
end Response.SATModel.ReverseReport

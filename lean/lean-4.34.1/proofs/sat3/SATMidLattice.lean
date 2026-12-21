module

public import SATMidRadial
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section

/-! Real Hilbert-space coordinates for the true blind-end direction. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory Set
open SAT
open Observation (coeff)
open SATModel.Boundary (regular rate)
open scoped RealInnerProductSpace
local notation "P" => SATModel.Boundary.prior
local notation "J" => Ico (0:ℝ) 1

abbrev Space := lp (fun _ : Index => ℝ) 2

def root (i : Index) := Real.sqrt (coeff i.1)

theorem root_sq (i : Index) : root i ^ 2 = coeff i.1 :=
  Real.sq_sqrt (by unfold coeff; positivity)

def pack (f : Index → ℝ) (h : Summable (fun i => coeff i.1 * f i ^ 2)) : Space :=
  ⟨fun i => root i * f i, by
    apply memℓp_gen
    refine h.congr fun i => ?_
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,mul_pow,root_sq]⟩

variable {ν : ChannelLaw}

def input (hcal : Calibrated P ν) : Space :=
  pack (nullSquaredDefect ν) (selected_null_defects_summable hcal)

theorem gen_norm {x p : ℝ} (hx : x ∈ J) (hp : p ∈ J) :
    HasSum (fun i : Index => coeff i.1 * generator i x p ^ 2) (2/((1-p^2)^3*(1-x^2))) := by
  have hn : ‖(p:ℂ)‖ = p := by rw [Complex.norm_real,Real.norm_of_nonneg hp.1]
  have hm : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
  have h := nullRadialVector_norm_hasSum (hn.trans_lt hp.2) (hm.trans_lt hx.2)
  simp only [nullRadialVector,norm_mul,norm_pow,Complex.norm_natCast,hm,hn] at h
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,generator] using h

def ray {x p : ℝ} (hx : x ∈ J) (hp : p ∈ J) : Space :=
  pack (fun i => generator i x p) (gen_norm hx hp).summable

def Represents (K : Space →L[ℝ] Space) : Prop :=
  ∀ {x p : ℝ} (hx : x ∈ J) (hp : p ∈ J) (i : Index),
    K (ray hx hp) i = root i * image i x p

theorem draw_valid (hcal : Calibrated P ν) :
    ∀ᵐ w ∂draw ν, w.1.1.val ∈ J ∧ point w ∈ J := by
  have hX : ∀ᵐ z ∂(pairLaw ν).toMeasure, z.1.val < 1 := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_lt measurable_subtypeVal measurable_const)).mp
    rw [(pair_cal hcal).fst]
    change ∀ᵐ x ∂(independent P P).map (Function.uncurry mult), x.val < 1
    apply (ae_map_iff mult_cont.measurable.aemeasurable
      (measurableSet_lt measurable_subtypeVal measurable_const)).mpr
    have ha : ∀ᵐ z ∂independent P P, z.1.val < 1 :=
      Measure.quasiMeasurePreserving_fst.ae regular.1
    filter_upwards [ha] with z hz
    exact (mul_le_of_le_one_right z.1.property.1 z.2.property.2).trans_lt hz
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ∈ Ioo (0:ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  unfold draw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX,
    Measure.quasiMeasurePreserving_snd.ae ht] with w hw hu
  refine ⟨⟨w.1.1.property.1,hw⟩,(point_mem w (Ioo_subset_Icc_self hu)).1,?_⟩
  unfold point
  nlinarith only [mul_pos (sub_pos.mpr hw) (sub_pos.mpr hu.2),
    mul_nonneg hu.1.le (sub_nonneg.mpr w.1.2.property.2)]

theorem input_nn (i : Index) (w : Sample) (ht : w.2 ∈ Icc (0:ℝ) 1) :
    0 ≤ weighted (generator i) w := by
  have hp := (point_mem w ht).1
  have hx := w.1.1.property.1
  have hh := sub_nonneg.mpr ht.2
  unfold weighted price generator
  positivity

theorem has_inner (x y : Space) :
    HasSum (fun i => x i * y i) ⟪x,y⟫ :=
  (lp.hasSum_inner (𝕜 := ℝ) x y).congr_fun fun _ => (Real.inner_apply _ _).symm

end Response.SATSign.Middle

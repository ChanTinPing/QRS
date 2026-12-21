module

public import Response.SAT.Maximum
public import Response.Observation.Major
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open Observation

def Interior (μ : ChannelLaw) :=
  (∀ᵐ p ∂μ.toMeasure, p.1.val < 1) ∧ Integrable (fun p => (1-p.1.val)⁻¹) μ.toMeasure

abbrev Triple := Input × Input × Input
def product (μ ν ξ : ChannelLaw) := μ.toMeasure.prod (ν.toMeasure.prod ξ.toMeasure)
def posterior (p : Triple) := p.1.2.val * (p.2.1.2.val * p.2.2.2.val)
def prior (p : Triple) := p.1.1.val * (p.2.1.1.val * p.2.2.1.val)
def adjustedEdge (μ ν ξ : ChannelLaw) :=
  ∫ p, adjusted (posterior p) (prior p) ∂product μ ν ξ

theorem triple_sum {μ : ChannelLaw} (hm : Interior μ) (ν ξ : ChannelLaw) :
    HasSum (fun i : ℕ × ℕ => coeff i.1 * (mixed μ (i.1+2) i.2 *
      (mixed ν (i.1+2) i.2 * mixed ξ (i.1+2) i.2))) (adjustedEdge μ ν ξ) := by
  have hx : ∀ᵐ p ∂product μ ν ξ, p.1.1.val < 1 :=
    Measure.quasiMeasurePreserving_fst.ae hm.1
  have hab : ∀ᵐ p ∂product μ ν ξ, posterior p ∈ Set.Icc (0:ℝ) 1 ∧
      0 ≤ prior p ∧ prior p ≤ p.1.1.val ∧ p.1.1.val < 1 := by
    filter_upwards [hx] with p hp
    have he (x y z : ER.UnitInterval) : 0 ≤ x.val*(y.val*z.val) ∧
        x.val*(y.val*z.val) ≤ x.val :=
      ⟨mul_nonneg x.property.1 (mul_nonneg y.property.1 z.property.1),
        mul_le_of_le_one_right x.property.1
          ((mul_le_of_le_one_left z.property.1 y.property.2).trans z.property.2)⟩
    have hh := he p.1.2 p.2.1.2 p.2.2.2
    have hk := he p.1.1 p.2.1.1 p.2.2.1
    exact ⟨⟨hh.1,hh.2.trans p.1.2.property.2⟩,hk.1,hk.2,hp⟩
  have hh := integrated (z := posterior) (u := prior)
    (by unfold posterior; fun_prop) (by unfold prior; fun_prop) hab (hm.2.comp_fst _)
  refine hh.congr_fun ?_
  intro i
  have he (p : Triple) : point i (posterior p) (prior p) =
      coeff i.1 * (mono (i.1+2) i.2 p.1 *
        (mono (i.1+2) i.2 p.2.1 * mono (i.1+2) i.2 p.2.2)) := by
    simp only [point,posterior,prior,mono,mul_pow]
    ring
  simp only [he,product,mixed,integral_const_mul]
  let f := mono (i.1+2) i.2
  rw [integral_prod_mul f (fun q : Input × Input => f q.1 * f q.2),integral_prod_mul f f]
end Response.SAT

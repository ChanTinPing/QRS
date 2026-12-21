module

public import Response.SAT.Bound
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open Observation

instance product_prob (μ ν ξ : ChannelLaw) : IsProbabilityMeasure (product μ ν ξ) := by
  unfold product; infer_instance

theorem edge_integrable {μ ν : ChannelLaw} (hm : Interior μ) (hn : Interior ν)
    (ξ : ChannelLaw) :
    Integrable (fun p => raw (posterior p) (prior p)) (product μ ν ξ) ∧
    Integrable (fun p => adjusted (posterior p) (prior p)) (product μ ν ξ) := by
  have hx : ∀ᵐ p ∂product μ ν ξ, p.1.1.val < 1 :=
    Measure.quasiMeasurePreserving_fst.ae hm.1
  have hy : ∀ᵐ p ∂product μ ν ξ, p.2.1.1.val < 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hn.1)
  have hh : ∀ᵐ p ∂product μ ν ξ,
      |raw (posterior p) (prior p)| ≤ 1 + (1-p.1.1.val)⁻¹ * (1-p.2.1.1.val)⁻¹ ∧
      |adjusted (posterior p) (prior p)| ≤ (1-p.1.1.val)⁻¹ := by
    filter_upwards [hx,hy] with p h1 h2
    have he (x y z : ER.UnitInterval) : 0 ≤ x.val*(y.val*z.val) ∧
        x.val*(y.val*z.val) ≤ x.val :=
      ⟨mul_nonneg x.property.1 (mul_nonneg y.property.1 z.property.1),
        mul_le_of_le_one_right x.property.1
          ((mul_le_of_le_one_left z.property.1 y.property.2).trans z.property.2)⟩
    have hp := he p.1.2 p.2.1.2 p.2.2.2
    refine costs ⟨hp.1,hp.2.trans p.1.2.property.2⟩ (he _ _ _).2 ?_ h1 h2
    unfold prior
    rw [mul_left_comm]
    exact (he _ _ _).2
  have hg := hm.2.mul_prod (hn.2.comp_fst ξ.toMeasure)
  constructor
  · apply ((integrable_const (μ := product μ ν ξ) (1:ℝ)).add hg).mono'
    · exact (show Measurable (fun p => raw (posterior p) (prior p)) by
        unfold raw logCost posterior prior; fun_prop).aestronglyMeasurable
    exact hh.mono fun _ h => (Real.norm_eq_abs _).le.trans h.1
  apply (hm.2.comp_fst (ν.toMeasure.prod ξ.toMeasure)).mono'
  · exact (show Measurable (fun p => adjusted (posterior p) (prior p)) by
      unfold adjusted logCost posterior prior; fun_prop).aestronglyMeasurable
  exact hh.mono fun _ h => (Real.norm_eq_abs _).le.trans h.2
end Response.SAT

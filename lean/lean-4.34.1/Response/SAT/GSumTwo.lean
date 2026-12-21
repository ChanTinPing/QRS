module

public import Response.SAT.GRealPrice
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection (State)
abbrev Panel := State × UnitInterval
def panel (A : ChannelLaw) (ρ : Law) := (coupled A A).prod ρ.toMeasure
instance (A : ChannelLaw) (ρ : Law) : IsProbabilityMeasure (panel A ρ) := by
  unfold panel coupled; infer_instance

variable {A : ChannelLaw} {ρ : Law}
theorem sum_two {w : Draw → ℝ} (f : Bool → Panel → ℝ) (F : Panel → ℝ)
    (hi : Integrable F (panel A ρ)) (hb : (∫ x, F x ∂panel A ρ) ≤ 1)
    (hm : ∀ o, Measurable (f o))
    (he : ∀ᵐ x ∂panel A ρ, (∀ o, w ((o,x.1),x.2) = f o x) ∧
      (∀ o, 0 ≤ f o x) ∧ f true x + f false x ≤ F x) :
    Integrable w (pool A ρ) ∧ (∫ z, w z ∂pool A ρ) ≤ 1 := by
  have hf (o : Bool) : Integrable (f o) (panel A ρ) := by
    refine hi.mono' (hm o).aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (hx.2.1 o)]
    cases o <;> linarith only [hx.2.2,hx.2.1 true,hx.2.1 false]
  let W (z : Bool × Panel) := f z.1 z.2
  have hw : Measurable W := measurable_from_prod_countable_right hm
  let m := (Measure.count (α := Bool)).prod (panel A ρ)
  have ht : Integrable W m :=
    (integrable_prod_iff hw.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hf,Integrable.of_finite⟩
  have h : (∫ z, W z ∂m) ≤ 1 := by
    unfold m
    rw [integral_prod _ ht,integral_count,Fintype.sum_bool]
    exact (integral_add (hf true) (hf false)).symm.le.trans
      ((integral_mono_ae ((hf true).add (hf false)) hi (he.mono fun _ hx => hx.2.2)).trans hb)
  have hp := measurePreserving_prodAssoc (Measure.count (α := Bool)) (coupled A A) ρ.toMeasure
  have hx : (fun z : Draw => W (z.1.1,z.1.2,z.2)) =ᵐ[pool A ρ] w := by
    have hh : ∀ᵐ z ∂m, W z = w ((z.1,z.2.1),z.2.2) :=
      (Measure.quasiMeasurePreserving_snd.ae he).mono fun z hz => (hz.1 z.1).symm
    exact hp.quasiMeasurePreserving.ae hh
  have hc := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := W)).mpr ht
  exact ⟨hc.congr hx,(integral_congr_ae hx).symm.le.trans
    ((hp.integral_comp (MeasurableEquiv.measurableEmbedding _) W).le.trans h)⟩
end Response.SAT.Frame
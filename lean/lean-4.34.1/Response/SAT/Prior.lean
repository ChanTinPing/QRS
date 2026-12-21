module

public import Response.SAT.Gram
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
variable {ρ : Law} {μ : ChannelLaw}

theorem Calibrated.fst (h : Calibrated ρ μ) :
    μ.toMeasure.map Prod.fst = ρ.toMeasure := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hh : Continuous (fun x => f x) := f.continuous
  rw [integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable]
  exact (h _ f.continuous).1

def Regular (ρ : Law) :=
  (∀ᵐ x ∂ρ.toMeasure, x.val < 1) ∧ Integrable (fun x => (1-x.val)⁻¹) ρ.toMeasure

theorem Calibrated.interior (h : Calibrated ρ μ) (hr : Regular ρ) : Interior μ := by
  obtain ⟨hh,hi⟩ := hr
  rw [← h.fst] at hh hi
  refine ⟨?_,hi.comp_measurable measurable_fst⟩
  exact (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_lt measurable_subtypeVal measurable_const)).mp hh

theorem no_gain_of_edge {T : ChannelLaw → ChannelLaw}
    {score price : ChannelLaw → ℝ} {rate : ℝ}
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    (hr : Regular ρ) (hl : 0 < rate)
    (hc : ContinuousOn score {μ | Calibrated ρ μ})
    (ht : ∀ μ, Calibrated ρ μ → Calibrated ρ (T μ))
    (hd : ∀ μ, Calibrated ρ μ → ∃ path : ℝ → ChannelLaw, path 0 = μ ∧
      (∀ x, 0 < x → x ≤ 1 → Calibrated ρ (path x)) ∧
      HasDerivWithinAt (score ∘ path) (4*rate*gap μ (T μ)) (Set.Ioi 0) 0)
    (h : Regions ρ T score price) (ν : ChannelLaw) (hn : Calibrated ρ ν) :
    score ν ≤ 0 := by
  apply no_gain hp hl hc ht _ h ν hn
  intro ξ hξ
  obtain ⟨f,h0,hf,hd'⟩ := hd ξ hξ
  have hw := ht ξ hξ
  exact ⟨_,f,h0,hf,gram (hξ.interior hr) (hw.interior hr) hξ hw,hd'⟩
end Response.SAT
#print axioms Response.SAT.no_gain_of_edge

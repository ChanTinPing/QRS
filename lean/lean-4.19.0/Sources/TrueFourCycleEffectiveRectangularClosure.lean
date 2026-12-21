module

public import TrueFourCycleEffectiveRectangularArms
public import TrueFourCycleEffectiveMixedEnvelopeClosure
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Matrix
open scoped BigOperators
noncomputable section

theorem effective_mixed_rectangular_closed_anchor
    {V I J X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X] (μ : Measure X)
    (I₀ : Finset I) (J₀ : Finset J)
    (A : I → X → Matrix V V ℝ) (C : X → Matrix V V ℝ)
    (B : J → X → Matrix V V ℝ) (w : X → ℝ) (E : Finset (V×V))
    {N d p q : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q)
    (hw : ∀ t,0≤w t) (hwInt : Integrable w μ) (hE : (E.card:ℝ)≤N*d)
    (hInt : ∀ e∈E,Integrable (fun t =>
      (∑ i∈I₀, ∑ j∈J₀, A i t * C t * (B j t).transpose) e.1 e.2) μ)
    (hBound : ∀ᵐ t ∂μ,
      let a := ∑ i∈I₀, A i t
      let b := (∑ j∈J₀, B j t).transpose
      ((∀ i j,|a i j|≤q/N) ∧ (∀ j,∑ i,|C t i j|≤w t) ∧
        (∀ j,∑ i,|b i j|≤p)) ∨
      ((∀ i,∑ j,|a i j|≤p) ∧ (∀ i,∑ j,|C t i j|≤w t) ∧
        (∀ i j,|b i j|≤q/N))) :
    (∑ e∈E,|∫ t, (∑ i∈I₀, ∑ j∈J₀, A i t * C t * (B j t).transpose) e.1 e.2 ∂μ|)
      ≤ (p*q)*(∫ t,w t ∂μ)*d := by
  classical
  simp_rw [effective_signed_rectangular_arms] at hInt ⊢
  exact effective_mixed_closed_anchor_integral μ (fun t=>∑ i∈I₀, A i t) C
    (fun t=>(∑ j∈J₀, B j t).transpose) w E hN hp hq hw hwInt hE hInt hBound

#print axioms effective_mixed_rectangular_closed_anchor
end
end JSP960.TrueFourCycle

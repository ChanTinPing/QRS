module

public import SATDotMomentCore
@[expose] public section

/-! Transfer one and the same real Gram dual to arbitrary continuous
payoffs, including a mixed posterior moment and its signed mass price. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Set MeasureTheory Real
open Response.ER (Law UnitInterval)
open Response.SAT

theorem actual_payoff_of_dual {ρ : Law} {ν : ChannelLaw} {d b V T K ε : ℝ}
    {D ℓ : UnitInterval → ℝ} {cross F : Input → ℝ} {L : ℝ}
    (hr : Regular ρ) (hcal : Calibrated ρ ν)
    (hd : 0 < d) (hb : 0 ≤ b) (hκ : K ≤ physicalKappa d ν)
    (hV : priorHalf ρ ≤ V)
    (hG : 2*(∫ u, cross u ∂ν.toMeasure) ≤ gramDiagonal ν+T)
    (hcross : Integrable cross ν.toMeasure)
    (hF : Continuous F) (hD : Continuous D) (hℓ : Measurable ℓ) (hl : ∀ x, |ℓ x| ≤ L)
    (hbox : ∀ u : Input, F u - 2*b*cross u ≤ D u.1+(u.2.val-u.1.val)*ℓ u.1+ε) :
    (∫ u, F u ∂ν.toMeasure) ≤ (∫ x, D x ∂ρ.toMeasure)+ε + b*(V+T-K/(2*d)) := by
  have hpow : Integrable F ν.toMeasure := compact_int hF
  have hD' : Integrable (fun u : Input => D u.1) ν.toMeasure :=
    compact_int (hD.comp continuous_fst)
  obtain ⟨hj,hj0⟩ := weighted_cancel hcal hℓ hl
  have hi := integral_mono (hpow.sub (hcross.const_mul (2*b)))
      ((hD'.add hj).add (integrable_const ε)) hbox
  simp only [Pi.sub_apply,Pi.add_apply] at hi
  have hsum : Integrable (fun u : Input => D u.1+(u.2.val-u.1.val)*ℓ u.1) ν.toMeasure :=
    hD'.add hj
  rw [integral_sub hpow (hcross.const_mul _), integral_const_mul,
    integral_add hsum (integrable_const ε), integral_add hD' hj,
    hj0, integral_const,probReal_univ,one_smul,add_zero,(hcal D hD).1] at hi
  have hh : K/(2*d) ≤ priorHalf ρ-gramDiagonal ν := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [actual_kappa_identity hr hcal,mul_comm (priorHalf ρ - gramDiagonal ν)] using hκ
  nlinarith only [hi, mul_le_mul_of_nonneg_left hG hb,
    mul_le_mul_of_nonneg_left hV hb,mul_le_mul_of_nonneg_left hh hb]

theorem actual_mixed_of_dual {prior : Law} {ν : ChannelLaw} {s t : ℕ} {rate a b V T K ε L M₀ : ℝ}
    {D ℓ : UnitInterval → ℝ} {cross : Input → ℝ}
    (regular : Regular prior) (rate_pos : 0<rate) (hcal : Calibrated prior ν) (hb : 0 ≤ b) (hκ : K ≤ physicalKappa rate ν)
    (hM : a*(mixed ν 2 0-M₀) ≥ 0) (hV : priorHalf prior ≤ V)
    (hG : 2*(∫ u, cross u ∂ν.toMeasure) ≤ gramDiagonal ν+T)
    (hcross : Integrable cross ν.toMeasure)
    (hD : Continuous D) (hℓ : Measurable ℓ) (hl : ∀ x, |ℓ x| ≤ L)
    (hbox : ∀ u : Input,
      u.2.val^s*u.1.val^t + a*u.2.val^2 - 2*b*cross u
        ≤ D u.1+(u.2.val-u.1.val)*ℓ u.1+ε) :
    mixed ν s t ≤ (∫ x, D x ∂prior.toMeasure)+ε+b*(V+T-K/(2*rate))-a*M₀ := by
  let f (u : Input) := u.2.val^s*u.1.val^t
  let g (u : Input) := a*u.2.val^2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := actual_payoff_of_dual (F:=f+g) regular hcal rate_pos hb hκ hV hG hcross (hf.add hg) hD hℓ hl hbox
  simp only [Pi.add_apply] at h
  rw [integral_add (compact_int hf) (compact_int hg)] at h
  change (∫ u, f u ∂ν.toMeasure)+(∫ u, a*u.2.val^2 ∂ν.toMeasure) ≤ _ at h
  rw [integral_const_mul] at h
  have he : (∫ u, u.2.val^2 ∂ν.toMeasure) = mixed ν 2 0 := by simp [mixed,mono]
  rw [he] at h
  change mixed ν s t + a*mixed ν 2 0 ≤ _ at h
  linarith only [h,hM]

#print axioms actual_payoff_of_dual
#print axioms actual_mixed_of_dual
end Response.SATSign.DotMoment

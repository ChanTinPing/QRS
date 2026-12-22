module

public import TrueFourCycleEffectiveAnchorEntrySum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators
noncomputable section

/-- A single shared physical mark still has one survival factor, so
after log-time change its central mass grows like exp(u), rather than
exp(2u). The signed ordered arms contribute only their two norm caps. -/
theorem effective_signed_shared_mark_anchor {I : Type*} [Fintype I]
    (A C B : ℝ→Matrix I I ℝ) {a b p q M : ℝ}
    (hab : a≤b) (hp : 0≤p) (hq : 0≤q) (hM : 0≤M)
    (hInt : ∀ i j, Integrable (fun s=>(A s*C s*B s) i j) (volume.restrict (Ioc a b)))
    (hCaps : ∀ s∈Ioc a b,
      (∀ i,columnAbs (A s) i≤p) ∧ (∀ j,rowAbs (B s) j≤q) ∧
      effectiveEntryAbsSum (C s)≤M*Real.exp s) :
    effectiveEntryAbsSum (effectiveEntryIntegral (volume.restrict (Ioc a b))
      (fun s=>A s*C s*B s)) ≤ (p*q)*M*Real.exp b := by
  let μ := volume.restrict (Ioc a b)
  have hw : Integrable (fun s=>M*Real.exp s) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable a b)
  have hMem : ∀ᵐ s ∂μ, s∈Ioc a b := ae_restrict_mem measurableSet_Ioc
  have h := effective_anchor_entry_sum_integral μ A C B _ hw hp hq hInt (hMem.mono hCaps)
  have hEval : (∫ s,M*Real.exp s ∂μ)=M*(Real.exp b-Real.exp a) := by
    change (∫ s in Ioc a b,M*Real.exp s)=_
    rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,integral_exp]
  rw [hEval] at h
  calc
    _ ≤ (p*q)*(M*(Real.exp b-Real.exp a)) := h
    _ = ((p*q)*M)*(Real.exp b-Real.exp a) := by ring
    _ ≤ (p*q)*M*Real.exp b := mul_le_mul_of_nonneg_left
      (sub_le_self (Real.exp b) (Real.exp_nonneg a)) (mul_nonneg (mul_nonneg hp hq) hM)

#print axioms effective_signed_shared_mark_anchor
end
end JSP960.TrueFourCycle

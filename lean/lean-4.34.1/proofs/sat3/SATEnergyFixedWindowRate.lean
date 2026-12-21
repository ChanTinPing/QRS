module

public import SATEnergyFixedWindowFull
@[expose] public section

/-! Arbitrary complete-word tests at a prescribed public type.
The incoming bare data are exposed before the legal history. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

abbrev Written (d : ℕ) := CountedReport (SignedLiteralEdgeReport d)
variable {d : ℕ}

def wordTicket (s : Bool) (w : Written d) : PublicType := ⟨w.1,publicSigns s w⟩

def atTicket (s : Bool) (t : PublicType) (f : Written d → ℝ≥0∞) (w : Written d) :=
  if wordTicket s w = t then f w else 0

theorem wordRateTest (s : Bool) (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d s t w * f ⟨t.1,w⟩) =
     ∫⁻ w,atTicket s t f w ∂(nativeLiteralWordSides d).law s := by
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have hm : Measurable (atTicket s t f) := measurable_of_countable _
  rcases t with ⟨k,b⟩
  rw [← Measure.sum_smul_dirac ((nativeLiteralWordSides d).law s),lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hm,smul_eq_mul]
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_eq_single k]
  · apply tsum_congr
    intro w
    simp [wordRate,atTicket,wordTicket,mul_ite,ite_mul]
  · intro n hn
    refine (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr ?_
    intro w
    have h : wordTicket s (d:=d) ⟨n,w⟩ ≠ ⟨k,b⟩ := fun e => hn (congrArg Sigma.fst e)
    simp [atTicket,h]

theorem wordRateVariable (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d false t w * f ⟨t.1,w⟩) =
      ∫⁻ p, ∫⁻ r, atTicket false t f (actualVariableSignedWord d (p,r))
         ∂rootedVariableMarkedKernel p ∂wholeStarLaw := by
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have hm : Measurable (atTicket false t f) := measurable_of_countable _
  rw [wordRateTest]
  change (∫⁻ w, atTicket false t f w ∂actualVariableSignedWordLaw d) = _
  rw [actualVariableSignedWordLaw,lintegral_map hm (actualVariableSignedWord_measurable d)]
  exact Measure.lintegral_compProd (hm.comp (actualVariableSignedWord_measurable d))

theorem wordRateClause (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d true t w * f ⟨t.1,w⟩) =
      ENNReal.ofReal Boundary.density *
        ∫⁻ w, atTicket true t f (actualClauseSignedWord d w) ∂actualClauseSignedWordBase := by
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have hm : Measurable (atTicket true t f) := measurable_of_countable _
  rw [wordRateTest]
  change (∫⁻ w, atTicket true t f w ∂actualClauseSignedWordLaw d) = _
  rw [actualClauseSignedWordLaw,lintegral_smul_measure,smul_eq_mul,lintegral_map hm
    (actualClauseSignedWord_measurable d)]

#print axioms wordRateVariable
#print axioms wordRateClause
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

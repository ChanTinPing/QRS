module

public import SATEnergyFixedWindowTagTriple
@[expose] public section

/-! Product of fresh labels at every valid type, including empty and
null types. The whole-word Palm identity and these product marginals
both refer to the native laws. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem arrays {d : ℕ} (s : Bool) (a : ∀ n : ℕ, Fin n → Tag d (!s)) (t : PublicType) :
    (∑' w, wordRate d s t w * arrayHit (d:=d) s a ⟨t.1,w⟩) =
    (∑' w, wordRate d s t w * arrayFee (d:=d) s a ⟨t.1,w⟩) := by
  cases s
  · rw [variableByCounts,variableByCounts]
    simp_rw [tagLayer (d:=d) a]
  · exact tagTriple (d:=d) a t

theorem fresh_tags : FreshTags := by
  intro d s t a
  let b : ∀ n : ℕ, Fin n → Tag d (!s) := fun n i =>
    if h : n = t.1 then a (Fin.cast h i) else tag (!s) (defaultSignedEdge d)
  have hb : b t.1 = a := by funext i; simp [b]
  have h := arrays (d:=d) s b t
  simp only [arrayHit,arrayFee,hb,mul_ite,mul_one,mul_zero] at h
  rw [typeRate,← ENNReal.tsum_mul_right]
  exact h

theorem socket_balance : SocketBalance := ⟨full_palm,fresh_tags⟩

#print axioms socket_balance
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

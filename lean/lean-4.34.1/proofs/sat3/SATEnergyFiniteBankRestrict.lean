module

public import SATEnergyFiniteClockBank
@[expose] public section

/-! The same finite law of fresh clock labels is obtained by restricting the
actual factory-wide private bank, not only by sampling a new ideal tree bank. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

theorem finiteProbe_iid_restrict {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] (p : Probe.Law X) (f : I ↪ J) :
    push (Probe.iid p J) (fun x i => x (f i))=Probe.iid p I := by
  let _ : MeasurableSpace X := ⊤
  have h : probeMeasure (push (Probe.iid p J) (fun x i => x (f i))) = probeMeasure (Probe.iid p I) := by
    rw [← probeMeasure_push,probeMeasure_iid_exact,probeMeasure_iid_exact]
    exact iid_read_injective (probeMeasure p) f f.injective
  apply law_weights
  intro x
  have hh : ENNReal.ofReal ((push (Probe.iid p J) (fun x i => x (f i))).w x) =
      ENNReal.ofReal ((Probe.iid p I).w x) := by
    simpa only [probeMeasure_singleton_weight] using congrArg (fun q : Measure (I→X) => q {x}) h
  have h' := congrArg ENNReal.toReal hh
  rwa [ENNReal.toReal_ofReal ((push (Probe.iid p J) (fun x i => x (f i))).nonneg x),
    ENNReal.toReal_ofReal ((Probe.iid p I).nonneg x)] at h'

def restrictFiniteClockBank {I J : Type} (f : I ↪ J) (L : ℕ) (z : FiniteClockBank J L) :
    FiniteClockBank I L :=
  (fun i => z.1 (f i.1,i.2),fun i => z.2 (f i))

theorem restrictFiniteClockBank_law {I J : Type} [Fintype I] [Fintype J]
    (δ : UnitInterval) (f : I ↪ J) (L : ℕ) :
    push (finiteClockBankLaw δ J L) (restrictFiniteClockBank f L)=finiteClockBankLaw δ I L := by
  let e : I×Fin L ↪ J×Fin L :=
    ⟨fun z => (f z.1,z.2),fun a b h => by
      have h₁ := congrArg (fun z : J×Fin L => z.1) h
      have h₂ := congrArg (fun z : J×Fin L => z.2) h
      exact Prod.ext (f.injective h₁) h₂⟩
  apply law_ext
  intro test
  rw [avg_push,finiteClockBankLaw,finiteClockBankLaw,avg_joint,avg_joint]
  rw [← finiteProbe_iid_restrict (roundLabelLaw δ) e,avg_push]
  apply congrArg (Probe.avg (Probe.iid (roundLabelLaw δ) (J×Fin L)))
  funext z
  rw [← finiteProbe_iid_restrict fairBitLaw f,avg_push]
  rfl

#print axioms restrictFiniteClockBank_law
end Response.SATModel.EnergyBridge

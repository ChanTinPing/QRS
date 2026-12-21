module

public import SATEnergyRedrawWordUpdate
@[expose] public section

/-! Conversion from the slate's socket index to a uniform marked port.
The public variable type includes degree and the full sequence of signs. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {Y : Type} [Fintype Y] (s : Frame Y)

theorem avg_reindex {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (e : X ≃ Z) (g : Z → ℝ) :
    avg (Probe.uniform Z) g = avg (Probe.uniform X) (fun i => g (e i)) := by
  unfold avg
  rw [← e.sum_comp (fun z => (Probe.uniform Z).w z * g z)]
  simp only [Probe.uniform,Fintype.card_congr e]

def readClause (v : ReportLaw s.colours) (f : UnitTest s.colours) (i : Fin 3) : ℝ :=
  ∫ x, fromWords (Probe.uniform (Fin s.u)) s.clauseWord (newSample s).garden.p i f x
    ∂Measure.pi (fun _ => (v true : Measure (SimplexRow s.colours)))

def readVariable (v : ReportLaw s.colours) (f : UnitTest s.colours)
    (p : OrderedVariablePorts s.deg) : ℝ :=
  ∫ x, fromWords (Probe.uniform (RowOf s.deg s.r p.1)) (s.typedWord p.1)
      (newSample s).garden.p p.2 f x
    ∂Measure.pi (fun _ => (v false : Measure (SimplexRow s.colours)))

theorem weakUpdate_clause (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v) (f : UnitTest s.colours) :
    (newSample s).garden.weakUpdate false f v =
      avg (Probe.uniform (Fin s.u × Fin 3)) (fun j => s.readClause v f j.2) := by
  rw [s.weakUpdate_eq_local v hb,avg_reindex (finProdFinEquiv : Fin s.u × Fin 3 ≃ _)]
  apply congrArg (avg _)
  funext p
  have ha : s.addr.symm (finProdFinEquiv p, false) = ⟨.inl p.1,p.2⟩ := by
    apply s.addr.symm_apply_eq.mpr
    rfl
  rw [ha]
  exact s.update_at_clause v f p.1 p.2

theorem weakUpdate_variable (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v) (f : UnitTest s.colours) :
    letI : Nonempty (OrderedVariablePorts s.deg) := ⟨rightIndex s.deg s.l s.r s.matchCount 0⟩
    (newSample s).garden.weakUpdate true f v =
      avg (Probe.uniform (OrderedVariablePorts s.deg)) (s.readVariable v f) := by
  let : Nonempty (OrderedVariablePorts s.deg) := ⟨rightIndex s.deg s.l s.r s.matchCount 0⟩
  rw [s.weakUpdate_eq_local v hb,avg_reindex (rightIndex s.deg s.l s.r s.matchCount).symm]
  apply congrArg (avg _)
  funext p
  have ha : s.addr.symm ((rightIndex s.deg s.l s.r s.matchCount).symm p,true) = ⟨.inr p.1,p.2⟩ := by
    apply s.addr.symm_apply_eq.mpr
    rfl
  rw [ha]
  exact s.update_at_variable v f p.1 p.2

#print axioms weakUpdate_clause
#print axioms weakUpdate_variable
end Response.SATModel.EnergyBridge.WindowTrace.Frame

module

public import SATReverseVariablePanelReindex
public import SATEnergyRestoredVariablePortLayer
public import SATReverseActualVariableTilt
@[expose] public section

/-! Deterministic decoder at arbitrary positive-arm entry positions.
Its random input is the *variable* cavity alone. The reverse clause
contributes its displayed panels and conjunction, never a private tape. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def restorePanel {d : ℕ} (i : ℕ) (P : StarPanel d) : StarPanel d :=
  match P.1 with
  | ⟨0,a⟩ => (⟨0,a⟩,P.2)
  | ⟨n+1,a⟩ => if h : i<n+1 then (⟨n+1,a ∘ (moveLastIndex ⟨i,h⟩).symm⟩,P.2)
      else P

theorem restorePanel_after_reindex (d n : ℕ) (a : Fin (n+1)→WholeClauseHalf)
    (b : CountedReport WholeClauseHalf) (r : MarkedPath) (j : Fin (n+1)) :
    let p : WholeStar := (⟨n+1,a⟩,b)
    let π := (moveLastIndex j).symm
    starPanel d (reindexOppStar p π,actualHistoryReindex p π r) =
    restorePanel j.val (starPanel d (p,r)) := by
  intro p π
  rw [panel_after_reindex]
  have aux (u : Fin (n+1)→ClausePanel d) (v : ArmPanel d) :
      ((⟨n+1,u ∘ π⟩,v) : StarPanel d) = restorePanel j.val (⟨n+1,u⟩,v) := by
    change _ = if h : j.val<n+1 then ((⟨n+1,u ∘ (moveLastIndex ⟨j.val,h⟩).symm⟩,v) : StarPanel d)
      else (⟨n+1,u⟩,v)
    rw [dite_eq_left j.isLt]
  exact aux (armPanel d true (p,r)).2 (armPanel d false (p,r))

def variableReadPanel (d : ℕ) (u : VariableRecord) : StarPanel d :=
  (starPanel d (recoverBareStar u.1,u.2)).swap

def visiblePositivePort (d : ℕ) (c : ClausePanel d) (u : VariableRecord) (i : ℕ) :
    AtWordPort (SignedLiteralEdgeReport d) :=
  let P := variableReadPanel d u
  readNamedPhysicalPort (panelWord d) (defaultWordPort (defaultSignedEdge d))
    (restorePanel i (addPanel P c),P.2.1+i)

theorem visiblePositivePort_measurable (d : ℕ) (c : ClausePanel d) (i : ℕ) :
    Measurable (fun u=>visiblePositivePort d c u i) := by
  let f : StarPanel d→AtWordPort (SignedLiteralEdgeReport d) := fun P=>
    readNamedPhysicalPort (panelWord d) (defaultWordPort (defaultSignedEdge d))
      (restorePanel i (addPanel P c),P.2.1+i)
  let _ : MeasurableSingletonClass (ArmPanel d) := countedReport_singleton
  exact (measurable_of_countable f).comp (measurable_swap.comp ((starPanel_measurable d).comp
    ((recoverBareStar_measurable.comp measurable_fst).prodMk measurable_snd)))

theorem visiblePositivePort_restored (d n : ℕ) (j : Fin (n+1))
    (z : (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf)
    (r : MarkedTriple) :
    let p := starFromLayer n (z.1.2,z.2)
    visiblePositivePort d (inputPanel d z.1.1 r.2) (gatherStar p.swap,r.1) j.val =
      actualVariableNamedRead d (restoredLayerVarWorld n j (z,r),z.2.1+j.val) := by
  intro p
  have h := restorePanel_after_reindex d n (Fin.lastCases z.1.1 z.1.2)
    z.2 (graftSelectedEdge p z.1.1 r) j
  let w := restoredLayerVarWorld n j (z,r)
  have hP : starPanel d w = restorePanel j.val
      (addPanel (variableReadPanel d (gatherStar p.swap,r.1)) (inputPanel d z.1.1 r.2)) := by
    unfold w variableReadPanel
    rw [restoredLayerVarWorld_eq]
    dsimp only
    rw [recoverBareStar_gather,← panel_after_graft]
    exact h
  have hI : (variableReadPanel d (gatherStar p.swap,r.1)).2.1=z.2.1 := by
    unfold variableReadPanel
    dsimp only
    rw [recoverBareStar_gather]
    rfl
  unfold visiblePositivePort
  dsimp only
  rw [← hP,hI]
  unfold readNamedPhysicalPort actualVariableNamedRead
  rw [panelWord_actual]
  rfl

#print axioms visiblePositivePort_restored
end Response.SATModel.ReverseReport

module

public import SATEnergyVariablePortMoveLast
public import SATEnergyLastPhysicalPortLIntegral
@[expose] public section

/-! An actual selected word queried at a specified occurrence has the same
law after physically moving that occurrence to its last slot. Only then
is Poisson marking used to average over all occurrences. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def appendedEdgeProbe (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞)
    (w : WholeStar×WholeClauseHalf) : ℝ≥0∞ :=
  ∫⁻ r,f (appendedLastPortRead d (w,r)) ∂halfFullKernel (actualAppendBare w)

theorem appendedEdgeProbe_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) : Measurable (appendedEdgeProbe d f) := by
  let k := halfFullKernel.comap actualAppendBare actualAppendBare_measurable
  have h := (hf.comp (appendedLastPortRead_measurable d)).lintegral_kernel_prod_right' (κ:=k)
  have hh : Measurable (fun w : WholeStar×WholeClauseHalf =>
      ∫⁻ r,f (appendedLastPortRead d (w,r)) ∂halfFullKernel (actualAppendBare w)) := by
    simpa only [k,Kernel.comap_apply,Function.comp_apply] using h
  unfold appendedEdgeProbe
  exact hh

theorem actualHalf_portRead_moveLast (d n : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) (a : Fin (n+1)→WholeClauseHalf) (b : CountedReport WholeClauseHalf) (j : Fin (n+1))
    (h₁ : halfFullKernel (reconstructBareOpp (n+1) (a,b)) =
      Measure.map (assembledHalf (reconstructBareOpp (n+1) (a,b))) (selectedPhysicalChildren (⟨n+1,a⟩,b)))
    (h₂ : halfFullKernel (reconstructBareOpp (n+1) (a∘moveLastIndex j,b)) =
      Measure.map (assembledHalf (reconstructBareOpp (n+1) (a∘moveLastIndex j,b)))
        (selectedPhysicalChildren (reindexOppStar (⟨n+1,a⟩,b) (moveLastIndex j)))) :
    (∫⁻ r,f (variablePortSymbol d true j.val ((⟨n+1,a⟩,b),r))
      ∂halfFullKernel (reconstructBareOpp (n+1) (a,b))) =
      appendedEdgeProbe d f ((⟨n,Fin.removeNth j a⟩,b),a j) := by
  let p : WholeStar := (⟨n+1,a⟩,b)
  let pi := moveLastIndex j
  let q := reindexOppStar p pi
  let G := fun i : ℕ => fun w : RootVariableWorld => f (variablePortSymbol d true i w)
  have hG (i : ℕ) : Measurable (G i) := hf.comp (variablePortSymbol_measurable d true i)
  have hp : halfFullKernel (gatherStar p) = Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p) := h₁
  have hq : halfFullKernel (gatherStar q) = Measure.map (assembledHalf (gatherStar q)) (selectedPhysicalChildren q) := h₂
  have he : q=appendOpposite (⟨n,Fin.removeNth j a⟩,b) (a j) := movedSlot_is_appended n a b j
  have hWord : (∫⁻ r,G j.val (p,r) ∂halfFullKernel (gatherStar p)) =
    ∫⁻ r,G n (q,r) ∂halfFullKernel (gatherStar q) := by
    let F := fun r : MarkedPath => G j.val (p,r)
    let H := fun r : MarkedPath => G n (q,r)
    have hF : Measurable F := (hG j.val).comp measurable_prodMk_left
    have hH : Measurable H := (hG n).comp measurable_prodMk_left
    change (∫⁻ r,F r ∂halfFullKernel (gatherStar p)) = ∫⁻ r,H r ∂halfFullKernel (gatherStar q)
    rw [hp,hq,← selectedChildren_reindex p pi,
      lintegral_map hF (assembledHalf_measurable _),
      lintegral_map hH (assembledHalf_measurable _)]
    let J := fun u : ChildHistoryFamily (gatherStar (reindexOppStar p pi)) =>
      H (assembledHalf (gatherStar (reindexOppStar p pi)) u)
    have hmJ : Measurable J := hH.comp (assembledHalf_measurable (gatherStar (reindexOppStar p pi)))
    change _ = ∫⁻ u,J u ∂Measure.map (oppReindexReports p pi) (selectedPhysicalChildren p)
    rw [lintegral_map hmJ (oppReindexReports_law p pi).measurable]
    apply lintegral_congr
    intro r
    exact congrArg f (variableSymbol_moveLast d n a b j r)
  have hLast : (∫⁻ r,G n (q,r) ∂halfFullKernel (gatherStar q)) =
      appendedEdgeProbe d f ((⟨n,Fin.removeNth j a⟩,b),a j) := by
    rw [he]
    rfl
  exact hWord.trans hLast

#print axioms appendedEdgeProbe_measurable
#print axioms actualHalf_portRead_moveLast
end Response.SATModel.EnergyBridge

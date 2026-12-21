module

public import TrueFourCycleRestoreOneDiagActualTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Classical
noncomputable section

theorem restore_one_named_clock {N : Type*} [Fintype N] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (i : N) :
    MeasurePreserving (fun z : N→ℝ=>z i) (Measure.pi (fun _ : N=>μ)) μ := by
  let e : Unit ↪ N := ⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩
  have hM := effective_heterogeneous_clock_marginal (fun _ : N=>μ) e
  have hU : MeasurePreserving (fun z : Unit→ℝ=>z ()) (Measure.pi fun _ : Unit=>μ) μ :=
    measurePreserving_piUnique (fun _ : Unit=>μ)
  exact hU.comp hM

/-- Genuine distinct physical labels: the two marks have independent
    uniform laws in the original named bank. No claim is made for two
    copies of the shared chord, whose lifetime remains one coordinate. -/
theorem restore_two_named_clocks {N : Type*} [Fintype N] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (i j : N) (hij : i≠j) :
    MeasurePreserving (fun z : N→ℝ=>(z i,z j)) (Measure.pi (fun _ : N=>μ)) (μ.prod μ) := by
  let e : Unit⊕Unit ↪ N :=
    ⟨Sum.elim (fun _=>i) (fun _=>j),by
      intro u v h
      rcases u with u|u <;> rcases v with v|v
      · exact congrArg Sum.inl (Subsingleton.elim u v)
      · exact (hij h).elim
      · exact (hij h.symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim u v)⟩
  have hM := effective_heterogeneous_clock_marginal (fun _ : N=>μ) e
  have hS := measurePreserving_sumPiEquivProdPi (fun _ : Unit⊕Unit=>μ)
  have hU : MeasurePreserving (fun z : Unit→ℝ=>z ()) (Measure.pi fun _ : Unit=>μ) μ :=
    measurePreserving_piUnique (fun _ : Unit=>μ)
  exact (hU.prod hU).comp (hS.comp hM)

end
end JSP960.TrueFourCycle

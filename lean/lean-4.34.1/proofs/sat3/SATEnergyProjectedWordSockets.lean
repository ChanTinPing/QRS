module

public import SATEnergySplitHighDegreeWords
@[expose] public section

/-! Projecting both physical word inventories through one common
sentinel alphabet preserves their equality on signed socket measures.
The one-slot repair may then be done only on the variable side. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set
namespace Response.SATModel.EnergyBridge

variable {X Y : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

omit [Countable X] [MeasurableSingletonClass X] [Countable Y] [MeasurableSingletonClass Y] in
theorem wordSocketKernel_map {f : X→Y} (hf : Measurable f) (w : CountedReport X) :
    wordSocketKernel (rawRead f w) = Measure.map f (wordSocketKernel w) := by
  unfold wordSocketKernel
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_dirac' hf]
  rfl

theorem wordSocketLaw_project {f : X→Y} (hf : Measurable f) (ν : Measure (CountedReport X)) :
    wordSocketLaw (Measure.map (rawRead f) ν) = Measure.map f (wordSocketLaw ν) := by
  ext s hs
  rw [Measure.map_apply hf hs]
  unfold wordSocketLaw
  rw [Measure.bind_apply hs wordSocketKernel_measurable.aemeasurable,
    Measure.bind_apply (hf hs) wordSocketKernel_measurable.aemeasurable]
  have hG : Measurable (fun w : CountedReport Y => wordSocketKernel w s) :=
    (Measure.measurable_coe hs).comp wordSocketKernel_measurable
  rw [lintegral_map hG (rawRead_meas hf)]
  exact lintegral_congr (fun w => by rw [wordSocketKernel_map hf,Measure.map_apply hf hs])

theorem split_projected_common_socket_marginals {f : X→Y} (hf : Measurable f)
    (V C : Measure (CountedReport X)) (h : wordSocketLaw V=wordSocketLaw C) (D : ℕ) :
    wordSocketLaw (splitLargeWordLaw (Measure.map (rawRead f) V) D) =
      wordSocketLaw (Measure.map (rawRead f) C) := by
  rw [splitLargeWordLaw_preserves_sockets,wordSocketLaw_project hf,wordSocketLaw_project hf,h]

#print axioms wordSocketLaw_project
#print axioms split_projected_common_socket_marginals
end Response.SATModel.EnergyBridge

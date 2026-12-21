module

public import TerminalDegreeLateEnergyThinPredictorEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Topology JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

theorem actual_static_sameM_TV_of_true_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hC4 : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1)) :
    ∀ᶠ i in atTop,(999/1000:ℝ)≤nativeSameMTV (W i) :=
  actual_static_sameM_TV_of_thin_predictor_and_true_C4 hInf ⟨0,1,2,by decide,by decide⟩
    (degree_gate_thin_actual_predictor_tail ⟨0,1,2,by decide,by decide⟩) hC4

#print axioms actual_static_sameM_TV_of_true_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

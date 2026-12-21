module

public import TrueFourCycleEffectiveRelativeCoreBoundedBootstrap
public import TrueFourCycleEffectiveRelativeCoreGatedWeight
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology

theorem effective_core_window_clamp_mem {S : ℝ} (hS : 0≤S) (v : ℝ) :
    degreeGateWindowClamp S v∈Icc 0 S := by
  unfold degreeGateWindowClamp
  exact ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩

theorem effective_core_window_clamp_eq {S v : ℝ} (h : v∈Icc 0 S) :
    degreeGateWindowClamp S v=v := by
  unfold degreeGateWindowClamp
  rw [max_eq_right h.1,min_eq_right h.2]

theorem effective_core_clamp_continuous {V : Type*} [TopologicalSpace V]
    {f : ℝ→V} {S : ℝ} (hS : 0≤S) (h : ContinuousOn f (Icc 0 S)) :
    Continuous (fun v=>f (degreeGateWindowClamp S v)) := by
  have hc : Continuous (degreeGateWindowClamp S) := by
    unfold degreeGateWindowClamp
    exact continuous_const.min (continuous_const.max continuous_id)
  exact h.comp_continuous hc (effective_core_window_clamp_mem hS)

theorem effective_core_clamp_eventually_eq {V : Type*}
    (f : ℝ→V) {S v : ℝ} (hv : v∈Ioo 0 S) :
    (fun w=>f (degreeGateWindowClamp S w)) =ᶠ[𝓝 v] f := by
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
  rw [effective_core_window_clamp_eq ⟨hw.1.le,hw.2.le⟩]

#print axioms effective_core_clamp_eventually_eq
#print axioms effective_core_clamp_continuous
end JSP960.TrueFourCycle

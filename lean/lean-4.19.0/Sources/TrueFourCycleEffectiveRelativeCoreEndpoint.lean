module

public import TrueFourCycleEffectiveRelativeCoreGatedWeight
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

theorem effective_core_relative_continuous_endpoint (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) {h ε : ℝ} (hh : 0<h)
    (hBound : ∀ s∈Set.Ico 0 (degreeGateNormHorizon h),(g (degreeGateTime h s))≠0 ∧
      |f (degreeGateTime h s)/g (degreeGateTime h s)-1|≤ε) :
    |f 1-g 1|≤ε*|g 1| := by
  let R := degreeGateNormHorizon h
  let t := degreeGateTime h
  have ht : Continuous t := by unfold t degreeGateTime; fun_prop
  have hR : 0<R := degree_gate_normal_horizon_pos h hh
  have H (s : ℝ) (hs : s∈Set.Ico 0 R) : |f (t s)-g (t s)|≤ε*|g (t s)| := by
    obtain ⟨hn,hb⟩ := hBound s hs
    change g (t s)≠0 at hn
    change |f (t s)/g (t s)-1|≤ε at hb
    have hAlg : f (t s)-g (t s)=(f (t s)/g (t s)-1)*g (t s) := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn]
    rw [hAlg,abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have HC : IsClosed {s | |f (t s)-g (t s)|≤ε*|g (t s)|} :=
    isClosed_le ((hf.comp ht).sub (hg.comp ht)).abs (continuous_const.mul (hg.comp ht).abs)
  have hClose : closure (Set.Ico 0 R) ⊆ {s | |f (t s)-g (t s)|≤ε*|g (t s)|} :=
    closure_minimal (by intro s hs; exact H s hs) HC
  rw [closure_Ico hR.ne] at hClose
  have Hend := hClose (show R∈Set.Icc 0 R from ⟨hR.le,le_rfl⟩)
  change |f (t R)-g (t R)|≤ε*|g (t R)| at Hend
  rw [show t R=1 by exact degree_gate_normal_time_final h hh] at Hend
  exact Hend

#print axioms effective_core_relative_continuous_endpoint
end
end JSP960.TrueFourCycle

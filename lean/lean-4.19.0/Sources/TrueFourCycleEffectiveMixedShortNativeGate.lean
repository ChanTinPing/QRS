module

public import TrueFourCycleEffectiveShortOccupiedNativeWeighted
public import TrueFourCycleEffectiveShortOccupiedSpokeNative
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

/-- Rescale a fixed pair of short arms before summing its actual rooted
wheel roster. The normalization keeps both outer-time powers explicit. -/
theorem effective_short_mixed_spoke_scalar {h U V A : ℝ} (p q : ℕ)
    (hh : 0<h) (hU : 0≤U) (hV : 0≤V)
    (hA : |A|≤((4/h)^(p+q+2)*2*(U^p/(p.factorial:ℝ))*
                (V^q/(q.factorial:ℝ)))*min (V*(Real.exp U-1)) (U*(Real.exp V-1))) :
    |A|≤ (4^(p+q+2)*2*(U^p/(p.factorial:ℝ))* (V^q/(q.factorial:ℝ))*
           (U+V)*Real.exp (U+V)) / h^(p+q+2) := by
  have hM : min (V*(Real.exp U-1)) (U*(Real.exp V-1))≤(U+V)*Real.exp (U+V) := by
    refine (min_le_left _ _).trans ?_
    have he : Real.exp U-1≤Real.exp (U+V) := by
      have h := Real.exp_monotone (le_add_of_nonneg_right hV : U≤U+V)
      linarith
    exact (mul_le_mul_of_nonneg_left he hV).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  refine hA.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_)
  rw [div_pow]
  ring

/-- If an amplitude is verified only on an additional host gate, the
fixed-prefix short-wheel budget applies to the actual gated observable
without replacing the prefix distribution by an independently sampled host. -/
theorem effective_short_weighted_paths_extra_gate (r : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ D C : ℝ,0≤C →
      ∀ (good : Graph→Prop) (w : ∀ G : Graph,effectivePhysicalClosedPath G r D→ℝ),
      (∀ G p,good G → |w G p|≤C/(lowerCommonD N)^(r+2)) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectivePhysicalWeightedClosedPaths N r D (fun G p => if good G then w G p else 0))
        (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤2*C*(N:ℝ)*lowerCommonD N := by
  filter_upwards [effective_short_weighted_paths_prefix_mean_eventually r ha,
    eventually_ge_atTop (12:ℕ)] with N h hN
  intro D C hC good w hw
  have hD : 0≤lowerCommonD N := by
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hco := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) (lowerCommonSteps N) le_rfl
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    exact ((Real.rpow_pos_of_pos hn _).trans_le hco.2.2.1).le
  apply h D C hC
  intro G p
  split_ifs with hg
  · exact hw G p hg
  · rw [abs_zero]
    positivity

#print axioms effective_short_weighted_paths_extra_gate
end
end JSP960.TrueFourCycle


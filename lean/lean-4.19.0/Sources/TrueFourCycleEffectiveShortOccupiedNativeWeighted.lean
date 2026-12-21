module

public import TrueFourCycleEffectiveShortOccupiedNativeEventually
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

def effectivePhysicalWeightedClosedPaths (N r : ℕ) (D : ℝ)
    (w : ∀ G : Graph,effectivePhysicalClosedPath G r D→ℝ) (G : Graph) : ℝ :=
  if ∀ e∈G.toFinset,e.1<e.2 ∧ e.2<N then ∑ p,|w G p| else 0

theorem effective_short_weighted_paths_prefix_mean_eventually (r : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ D C : ℝ,0 ≤ C →
      ∀ (w : ∀ G : Graph,effectivePhysicalClosedPath G r D→ℝ),
      (∀ G p, |w G p| ≤ C/(lowerCommonD N)^(r+2)) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectivePhysicalWeightedClosedPaths N r D w) (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤
          2*C*(N:ℝ)*(lowerCommonD N) := by
  filter_upwards [effective_short_physical_paths_prefix_mean_eventually r ha,
    eventually_ge_atTop (12:ℕ)] with N hMe hN D C hC w hw
  have hnP : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let h := lowerCommonD N
  have hh : 0<h := by
    have hco := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) (lowerCommonSteps N) le_rfl
    unfold h
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    exact (Real.rpow_pos_of_pos hnP _).trans_le hco.2.2.1
  let Q := C/h^(r+2)
  have hQ : 0≤Q := by unfold Q; positivity
  have hDom (G : Graph) :
      effectivePhysicalWeightedClosedPaths N r D w G≤Q*effectivePhysicalClosedPathScore N r D G := by
    unfold effectivePhysicalWeightedClosedPaths effectivePhysicalClosedPathScore
    split_ifs
    · exact (Finset.sum_le_sum (s:=Finset.univ) (fun p _=>hw G p)).trans_eq
        (by simp [Q,h,mul_comm])
    · simp
  have hMean := guardedHostMean_mono (physicalCompleteOffers N) (t4ActualGood N a) _ _ hDom (lowerCommonSteps N) 0 (physicalCompleteGraph N)
  refine hMean.trans ?_
  rw [guardedHostMean_mul]
  refine (mul_le_mul_of_nonneg_left (hMe D) hQ).trans_eq ?_
  change C/h^(r+2)*(2*(N:ℝ)*h^(r+3))=2*C*(N:ℝ)*h
  rw [show r+3 = (r+2)+1 by omega,pow_succ]
  field_simp [hh.ne']; ring

#print axioms effective_short_weighted_paths_prefix_mean_eventually
end
end JSP960.TrueFourCycle


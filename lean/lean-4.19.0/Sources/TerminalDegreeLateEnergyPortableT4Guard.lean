module

public import TerminalDegreeLateEnergyThinActualGuard
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation IntegerCut
open scoped Topology Classical
noncomputable section

theorem late_degree_reciprocal_actual_stripe_tail (M : ℕ) (hM : 3≤M) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,trackingHit (physicalCompleteOffers N) ∅
      (fun z=>actualCut (1/(M:ℝ)) N≤z.index)
      (fun z=>¬sharedBFLStripe N M (1/(24*(M:ℝ))) z)
      (actualCut (1/(M:ℝ)) N) (physicalCompleteTrackingState N) ≤(N:ℝ)^(-q) := by
  have h3 : (3:ℝ)≤M := by exact_mod_cast hM
  have hM0 : (0:ℝ)<M := by linarith
  have hZ : 0<1/(M:ℝ) := by positivity
  have hUp : 1/(M:ℝ)≤1/3 := one_div_le_one_div_of_le (by norm_num) h3
  have A (c : ℝ) (hc : c≠0) : 1/(c*(M:ℝ))=(1/(M:ℝ))/c := by
    field_simp
    ring
  apply eventually_portableBFL_unconditional_from_physical M
    (γ':=(1/(24*(M:ℝ)))/2) (a:=(1/(96*(M:ℝ)))) (η:=(1/(96*(M:ℝ))))
    (ηD:=(1/(96*(M:ℝ)))) (ηS:=(1/(96*(M:ℝ)))) (ε:=1/(6*(M:ℝ)))
    (bPow:=1/(6*(M:ℝ)))
  case hPhys =>
    apply eventually_bflRole_portable_closed_physical_drift M
    all_goals first | exact hM | exact le_rfl | (linarith only [hUp]) | positivity | (try simp only [A 2 (by norm_num), A 12 (by norm_num), A 6 (by norm_num), A 24 (by norm_num), A 96 (by norm_num)]; simp only [div_eq_mul_inv] at *; linarith only [hZ,hUp])
  all_goals first | exact hq | first | exact hM | exact le_rfl | (linarith only [hUp]) | positivity | (try simp only [A 2 (by norm_num), A 12 (by norm_num), A 6 (by norm_num), A 24 (by norm_num), A 96 (by norm_num)]; simp only [div_eq_mul_inv] at *; linarith only [hZ,hUp])

theorem late_degree_reciprocal_actual_full_guard_tail (M j : ℕ) (hM : 3≤M) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (actualCut (1/(M:ℝ)) n) (physicalCompleteGraph n))
        (fun w=>decide (¬traceGood
          (lateDegreePortableGuard (1/(M:ℝ)) (1/(96*(M:ℝ))) j n)
          0 (physicalCompleteGraph n) w)) ≤4*(n:ℝ)^(-q) := by
  have h3 : (3:ℝ)≤M := by exact_mod_cast hM
  have hM0 : (0:ℝ)<M := by linarith
  have hZ : 0<1/(M:ℝ) := by positivity
  have hUp : 1/(M:ℝ)≤1/3 := one_div_le_one_div_of_le (by norm_num) h3
  have A (c : ℝ) (hc : c≠0) : 1/(c*(M:ℝ))=(1/(M:ℝ))/c := by
    field_simp
    ring
  have A96 := A 96 (by norm_num)
  have A24 := A 24 (by norm_num)
  have hGuard := eventually_portable_terminal_guard_from_strips (1/(M:ℝ)) (1/(96*(M:ℝ)))
    ((1/(96*(M:ℝ)))/2) (1/(24*(M:ℝ))) M j hM hZ.le
    (by linarith only [hUp]) le_rfl
    (by rw [A96,A24]; linarith only [hZ])
    (by positivity)
    (by rw [A96]; linarith only [hUp])
    (by rw [A96]; linarith only [hZ])
    (by rw [A96]; linarith only [hZ]) q
  filter_upwards [hGuard,late_degree_reciprocal_actual_stripe_tail M hM q hq] with n hg hs
  have hEq : trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut (1/(M:ℝ)) n≤z.index)
      (fun z=>¬portableBFLBeforeStrips (1/(M:ℝ)) n M (1/(24*(M:ℝ))) z.index z.graph)
      (actualCut (1/(M:ℝ)) n) (physicalCompleteTrackingState n) =
    trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut (1/(M:ℝ)) n≤z.index)
      (fun z=>¬sharedBFLStripe n M (1/(24*(M:ℝ))) z)
      (actualCut (1/(M:ℝ)) n) (physicalCompleteTrackingState n) := by
    apply trackingHit_congr_on_reached_prefix _ ∅ _ _ _ (physicalCompleteStateOK n)
      (actualCut (1/(M:ℝ)) n) (actualCut (1/(M:ℝ)) n) _
      (physicalCompleteStateOK_start n) (by simp [physicalCompleteTrackingState])
    · intro z v hz hv
      exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp hv).2.1
    · intro z hz hi
      simp only [portableBFLBeforeStrips_iff,hi,hz,true_and]
  rw [hEq] at hg
  linarith only [hg,hs]


#print axioms late_degree_reciprocal_actual_full_guard_tail
end
end JSP960.TerminalDegreeAdaptive

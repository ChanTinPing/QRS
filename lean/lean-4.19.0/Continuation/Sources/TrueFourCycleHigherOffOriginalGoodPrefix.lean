module

public import TrueFourCycleHigherOffActualCellAnnealed
public import TrueFourCycleNativeTerminalCanonicalNoise
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter
open scoped Classical Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The same accepted history pays the physical row/wheel calibration
and the padded support spread. No law is conditioned anew on an induced
seed case. Forecast-density truncation remains a separate condition. -/
theorem eventually_higher_off_original_good_prefix (q : ℝ) (hq : 0≤q) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let a := nativeC4CutA
      (prob (actualRankLaw T) (fun r=>!actualRankGate T H g (nativeC4Strong n) r)≤(n:ℝ)^(-q)) ∧
      (∀ width : ℕ, InducedSpreadTracker T (nativeC4Strong n) width H n
        (lowerCommonM₀ n) ((n:ℝ)^(-a)) (lowerCommonEll n)) ∧
      ∀ h : PrefixTrace H, traceGood (nativeC4Strong n) 0 g h →
        ∀ seen : Finset ℕ, seen.card≤4 →
        NativeTerminalEndpoint n a T (host g h) ∧
          (∀ U∈higherOffNativeRoster T (host g h) seen,
            Eligible (host g h) U ∧ enabled (within seen (host g h).toFinset) U=true) ∧
          BannedPrivateUpper (host g h) (higherOffNativeRoster T (host g h) seen)
            (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n)
            (3*(n:ℝ)^(-a/4)) J := by
  filter_upwards [eventually_native_c4_strong_bad q hq,eventually_native_c4_base_data,
    eventually_canonical_native_C4_handoff,eventually_higher_off_one_roster_price_on_true_endpoint
      native_c4_cut_a_pos (by simpa [sharedCutEta] using native_c4_cut_a_thin) J,
    eventually_ge_atTop (12:ℕ)] with n hBad hBase hPhys hPrice hn
  intro T g H a
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hM
  refine ⟨hBad,fun width=>shared_c4_induced_tracker_all_caps width T g (nativeC4Base n) hBase hm,?_⟩
  intro h hKeep seen hSeen
  have hEnd : nativeC4Strong n H (host g h) := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hKeep
  have hNative : NativeTerminalEndpoint n a T (host g h) :=
    (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  exact ⟨hNative,hPrice T (host g h) seen hSeen hNative⟩

#print axioms eventually_higher_off_original_good_prefix
end
end JSP960.TrueFourCycle

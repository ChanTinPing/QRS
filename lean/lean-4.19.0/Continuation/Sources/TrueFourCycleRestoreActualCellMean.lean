module

public import TrueFourCycleRestoreOneDiagActualTransfer
public import TrueFourCycleRestoreSupportAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Catalog
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity.SameM
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
/-- No conditional probability given a rare rim support is used here.
    This folds the literal per-cell transfer into the actual true
    accepted-prefix mixture, preserving the same cfg, b and support. -/
theorem eventually_restore_actual_cell_mean_comparison :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ F : Finset Edge,
      distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 → adjacentOccupiedInCell v F →
      3≤F.card → F.card≤5 →
      let a := v.1
      let b := v.2.1
      let c := v.2.2.1
      let d := v.2.2.2
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let h := lowerCommonSteps n
      let os (w : PrefixTrace h) := restoreExternalSuffix a b c d T (host g w)
      let μ (w : PrefixTrace h) : Measure (OfferType (os w)×Fin 1→ℝ) :=
        PriorityClockLaw.clockMeasure clockMeasure
      let D := lowerCommonD n
      let η := 3*(n:ℝ)^(-nativeC4CutA/4)
      ∀ (cfg : ∀ w : PrefixTrace h,Option (RestoreActualPacket a b c d F w))
        (keep : PrefixTrace h→Bool) (f : PrefixTrace h→ℝ),
        (∀ w∈(restorePrefixLaw n).outcomes,keep w=true →
          higherOffNativeKeep n w=true ∧ ∃ R,cfg w=some R ∧
          |f w|≤4*(nativePrefixMeanDensity n (host g w))^((Finset.univ\higherOffCellLive v F).card)*
            (((μ w) {y | restorePaidExcess a b c d T (host g w) F F.card D η R y}).toReal+
             ((μ w) {y | ¬higherOffTerminalClockGate (nativeTerminalDepth n) y}).toReal)) →
        mean (restorePrefixLaw n) (fun w=>if keep w then |f w| else 0)≤
          8*(n:ℝ)^(-291/100:ℝ) := by
  filter_upwards [eventually_restore_actual_first_excess_cell_rate,restore_registered_one_bank_gate_tail 10,
    eventually_higher_off_native_pad,eventually_higher_off_native_density_and_capacity,
    eventually_ge_atTop (1:ℕ)] with n hPaid hClock hpad hDensity hn
  intro v F hd hOcc hF3 hF5 a b c d T g h os μ D η cfg keep f hPoint
  let Λ := restorePrefixLaw n
  let A (w : PrefixTrace h) : Set (OfferType (os w)×Fin 1→ℝ) :=
    {y | traceGood (nativeC4Strong n) 0 g w ∧
      ∃ R,cfg w=some R ∧ restorePaidExcess a b c d T (host g w) F F.card D η R y}
  let B (w : PrefixTrace h) : Set (OfferType (os w)×Fin 1→ℝ) :=
    {y | traceGood (nativeC4Strong n) 0 g w ∧ ¬higherOffTerminalClockGate (nativeTerminalDepth n) y}
  have hE : mixedClockMass Λ μ A≤(n:ℝ)^(3/100:ℝ)*(higherOffNativePad n)^(F.card+1) :=
    hPaid a b c d F hF3 hF5 cfg
  have hB : mixedClockMass Λ μ B≤(n:ℝ)^(-10:ℝ) := by
    unfold mixedClockMass
    calc
      _ ≤ ∑ w∈Λ.outcomes,Λ.weight w*(n:ℝ)^(-10:ℝ) := by
        refine sum_le_sum fun w hw=>mul_le_mul_of_nonneg_left ?_ (Λ.weight_nonneg w hw)
        by_cases hg : traceGood (nativeC4Strong n) 0 g w
        · simpa only [B,hg,true_and] using hClock a b c d w hg
        · have hEmpty : B w=(∅:Set (OfferType (os w)×Fin 1→ℝ)) := by ext y; simp [B,hg]
          rw [hEmpty,measure_empty,ENNReal.toReal_zero]
          positivity
      _ = _ := by rw [←sum_mul,Λ.total,one_mul]
  refine restore_single_diagonal_compare_annealed_cell Λ μ A B keep
    (fun w=>nativePrefixMeanDensity n (host g w)) f hn v F (higherOffNativePad n) hd hOcc hpad
    (fun w hw hK=>?_) (fun w hw hK=>?_) hE hB
  · obtain ⟨hK',_⟩ := hPoint w hw hK
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hK'
    have hCan : Canonical (host g w) := by
      apply actual_accepted_prefix_host_canonical
      intro e he
      exact (completeInitial_mem n e.1 e.2).mp he |>.1
    obtain ⟨h0,h1,_⟩ := hDensity _ hCan hK'.2
    exact ⟨h0,h1⟩
  · obtain ⟨hK',R,hR,hf⟩ := hPoint w hw hK
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hK'
    have hg : traceGood (nativeC4Strong n) 0 g w := hK'.1
    have hEq : A w={y | restorePaidExcess a b c d T (host g w) F F.card D η R y} := by
      ext y
      simp only [A,hg,true_and,hR,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨R',hE,hPaid⟩
        exact (Option.some.inj hE).symm ▸ hPaid
      · exact fun h=>⟨R,rfl,h⟩
    simpa only [hEq,B,hg,true_and] using hf

end
end JSP960.TrueFourCycle

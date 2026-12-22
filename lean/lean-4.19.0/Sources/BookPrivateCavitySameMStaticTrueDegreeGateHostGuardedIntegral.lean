module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCurvatureLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology Interval
noncomputable section

theorem degree_gate_guarded_mean_continuousOn (T : Finset Offer) (good : ℕ → Graph → Prop)
    (F : Graph → ℝ→ℝ) (h : ∀ G,ContinuousOn (F G) (Set.Icc 0 1))
    (n i : ℕ) (G : Graph) :
    ContinuousOn (fun a=>guardedHostMean T good (fun H=>F H a) n i G) (Set.Icc 0 1) := by
  induction n generalizing i G with
  | zero =>
    by_cases hG : good i G
    · simpa [guardedHostMean,hG] using h G
    · simpa [guardedHostMean,hG] using (continuousOn_const : ContinuousOn (fun _ : ℝ=> (0:ℝ)) (Set.Icc 0 1))
  | succ n ih =>
    by_cases hG : good i G
    · simp only [guardedHostMean,hG,ite_true]
      exact (continuousOn_finsetSum _ (fun t _=>ih (i+1) (removeOffer G t))).div_const _
    · simpa [guardedHostMean,hG] using (continuousOn_const : ContinuousOn (fun _ : ℝ=> (0:ℝ)) (Set.Icc 0 1))

theorem degree_gate_guarded_mean_integral (T : Finset Offer) (good : ℕ → Graph → Prop)
    (F : Graph → ℝ→ℝ) (h : ∀ G,ContinuousOn (F G) (Set.Icc 0 1))
    (n i : ℕ) (G : Graph) :
    guardedHostMean T good (fun G => ∫ a in (0:ℝ)..1,F G a) n i G =
      ∫ a in (0:ℝ)..1,guardedHostMean T good (fun G=>F G a) n i G := by
  induction n generalizing i G with
  | zero =>
    by_cases hG : good i G <;> simp [guardedHostMean,hG]
  | succ n ih =>
    by_cases hG : good i G
    · simp only [guardedHostMean,hG,ite_true]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
      · congr 1
        exact sum_congr rfl (fun t _=>ih (i+1) (removeOffer G t))
      · intro t _
        exact (degree_gate_guarded_mean_continuousOn T good F h n (i+1) (removeOffer G t)).intervalIntegrable_of_Icc zero_le_one
    · simp [guardedHostMean,hG]

theorem degree_gate_native_root_curv_continuousOn (N : ℕ) (G : Graph) (e : Edge) (t base : Offer)
    (hOrder : e.1≤e.2) :
    ContinuousOn (degreeGateNativeRootCurvLimit N G e t base) (Set.Icc 0 1) := by
  apply (degree_gate_native_root_curv_limit N G e t base hOrder).continuousOn
  apply Eventually.frequently
  refine Eventually.of_forall ?_
  intro d
  unfold degreeGateDirectCurv
  exact (degree_gate_curv_continuous _ _ _).continuousOn

theorem degree_gate_physical_curv_limit_abs_continuousOn (N : ℕ) (G : Graph) (base : Offer) :
    ContinuousOn (degreeGatePhysicalCurvLimitAbs N G base) (Set.Icc 0 1) := by
  apply continuousOn_finsetSum
  intro e he
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
  apply continuousOn_finsetSum
  intro t _
  exact (degree_gate_native_root_curv_continuousOn N G e t base hE.1.le).abs

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

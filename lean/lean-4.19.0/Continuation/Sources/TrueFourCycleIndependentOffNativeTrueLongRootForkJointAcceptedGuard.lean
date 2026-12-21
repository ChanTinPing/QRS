module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpenedAcceptedGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offLongRootJointGuard (r N i : ℕ) (G : Graph) : Prop :=
  offShortReleaseGood N i G ∧
    offLongRootSharpGuard N i G ∧ degreeGateStrongPrefix N r nativeGradientA i G

private theorem off_long_root_traceGood_and {H : ℕ} (P Q : ℕ→Graph→Prop)
    (i : ℕ) (g : Graph) (w : PrefixTrace H) :
    traceGood P i g w → traceGood Q i g w →
      traceGood (fun i G=>P i G∧Q i G) i g w := by
  induction H generalizing i g with
  | zero => intro hP hQ; exact ⟨hP,hQ⟩
  | succ H ih =>
    intro hP hQ
    change _ ∧ w.1.isSome ∧ _ at hP hQ ⊢
    exact ⟨⟨hP.1,hQ.1⟩,hP.2.1,ih _ _ w.2 hP.2.2 hQ.2.2⟩

theorem off_long_root_joint_accepted_guard_failure :
    ∃ r : ℕ,Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w)))
      atTop (𝓝 0) := by
  have hA : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAγ : nativeGradientA<canonicalBFLGamma := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  let c := nativeGradientA/12
  have hc : 0<c := by unfold c; positivity
  have h6 : 6*c≤nativeGradientA := by unfold c; linarith
  have h6ε : 6*c≤2*sharedCutEta := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have h6m : 6*c≤1/2 := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨r,hK⟩ := degree_gate_strong_prefix_base_loss hc h6 h6ε h6m 1 (by norm_num)
  refine ⟨r,?_⟩
  let f (N : ℕ) := prob (independentOffPrefixLaw N)
    (fun w=>decide (¬traceGood (offShortReleaseGood N) 0 (physicalCompleteGraph N) w))
  let g (N : ℕ) := prob (independentOffPrefixLaw N)
    (fun w=>decide (¬traceGood (offLongRootSharpGuard N) 0 (physicalCompleteGraph N) w))
  let h (N : ℕ) := 7*(N:ℝ)^(-1:ℝ)
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 7)
  have hLim := (off_short_release_actual_guard_failure.add off_long_root_sharp_accepted_guard_failure).add hh
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>by
      unfold prob
      exact Finset.sum_nonneg fun w hw => mul_nonneg ((independentOffPrefixLaw n).weight_nonneg w hw)
        (by unfold bit; split <;> norm_num))) ?_ hLim
  filter_upwards [hK,t4_eventually_cut_gate hA hAγ 1 (by norm_num)] with N hK hT4
  let T := physicalCompleteOffers N
  let H := lowerCommonSteps N
  let G := physicalCompleteGraph N
  let A := actualRankGate T H G (t4ActualGood N nativeGradientA)
  let B := actualRankGate T H G (degreeGateStrongPrefix N r nativeGradientA)
  have hrank : prob (actualRankLaw T) (fun z=>!B z)≤h N := by
    refine (prob_mono_on _ _ (fun z=>!A z || (A z && !B z)) ?_).trans ?_
    · intro z _ hz
      cases hAz : A z <;> simp [hAz,hz]
    · exact (finite_prob_or_bound (actualRankLaw T) _ _).trans (by
        change prob (actualRankLaw T) (fun z=>!A z)+
          prob (actualRankLaw T) (fun z=>A z && !B z)≤_
        have h₁ : prob (actualRankLaw T) (fun z=>!A z) ≤5*(N:ℝ)^(-1:ℝ) := hT4
        have h₂ : prob (actualRankLaw T) (fun z=>A z && !B z) ≤2*(N:ℝ)^(-1:ℝ) := hK
        unfold h
        linarith only [h₁,h₂])
  let D := prefixLaw T H G
  let P := offShortReleaseGood N
  let Q := offLongRootSharpGuard N
  let W := degreeGateStrongPrefix N r nativeGradientA
  have hW : prob D (fun w=>decide (¬traceGood W 0 G w))≤h N := by
    unfold D
    rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup N)]
    simpa [B,W,actualRankGate,decide_not] using hrank
  change prob D _≤ f N+g N+h N
  refine le_trans ?_ (add_le_add_left hW (f N+g N))
  unfold f g
  change prob D (fun w=>decide (¬traceGood (offLongRootJointGuard r N) 0 G w)) ≤ prob D (fun w=>decide (¬traceGood P 0 G w)) + prob D (fun w=>decide (¬traceGood Q 0 G w)) + prob D (fun w=>decide (¬traceGood W 0 G w))
  unfold prob
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hwD
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hwD)
  by_cases hp : traceGood P 0 G w <;> by_cases hq : traceGood Q 0 G w <;> by_cases hw : traceGood W 0 G w
  · have hGood := off_long_root_traceGood_and P (fun i g=>Q i g∧W i g) 0 G w hp
      (off_long_root_traceGood_and Q W 0 G w hq hw)
    change traceGood (offLongRootJointGuard r N) 0 G w at hGood
    simp [bit,hGood,hp,hq,hw]
  all_goals
    by_cases ht : traceGood (offLongRootJointGuard r N) 0 G w <;> norm_num [bit,ht,hp,hq,hw]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

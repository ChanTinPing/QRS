module

public import TrueFourCycleIndependentOffNativeSharedUnequalActualRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem off_native_shared_unequal_actual_paid_image_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ l r k : ℕ, k≤l →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((offNativeSharedUnequalPaidImage N (physicalCompleteOffers N) G l r k).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        2^(k+3) * (((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^(u-1)) := by
  filter_upwards [off_native_shared_unequal_repeated_packet_mean hc hca hcw hcm K] with N hR
  intro i hi l r k hk u hSize L hL p hp
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G := physicalCompleteGraph N
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^(u-1)
  have hB : 0≤B := by unfold B; positivity
  let X := offNativeSharedUnequalForcedPlans k (l-k) (r-k)
  let Q := degreeGateRepeatPatterns l r k
  let F := fun D (j : DegreeGateRepeatPattern l r k) H =>
    offNativeUnequalRepeatedSectorImage N A H l r k j.1.val j.2.1.val j.2.2.val D
  refine (degree_gate_guarded_mean_finset_biUnion A good G i 0 X
    (fun D H=>Q.biUnion (fun j=>F D j H))).trans ?_
  calc
    _ ≤ ∑ D∈X,((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3*B := by
      apply Finset.sum_le_sum
      intro D _
      refine (degree_gate_guarded_mean_finset_biUnion A good G i 0 Q (F D)).trans ?_
      calc
        _ ≤ ∑ j∈Q,((u:ℝ)+2)^3*B := by
          exact Finset.sum_le_sum fun j hj=>hR i hi l r k D j hj hSize L hL hp
        _ = (Q.card:ℝ)*(((u:ℝ)+2)^3*B) := by simp
        _ ≤ _ := by
          have hCard : (Q.card:ℝ)≤((l+1)*(r+1)*u:ℕ) := by
            exact_mod_cast degree_gate_repeat_patterns_card l r k
          exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      have hX : (X.card:ℝ)≤(2:ℝ)^(k+3) := by
        exact_mod_cast off_native_shared_unequal_forced_plans_card k (l-k) (r-k)
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq ?_
      unfold B
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

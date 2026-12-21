module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraPacketMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem off_native_minimal_two_extra_actual_paid_image_mean {a c : ℝ} (equal : Bool)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ d l r k : ℕ, k≤l →
      let u := l+(r-k)
      u≤d → (3+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((offNativeMinimalTwoExtraPaidImage equal N d (physicalCompleteOffers N) G l r k).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        2^(u+1) * (((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^6*(2*(d:ℝ)+2)^2) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*(L:ℝ)^(u-1)) := by
  filter_upwards [off_native_minimal_two_extra_packet_mean equal hc hca hcw hcm K, eventually_ge_atTop (12:ℕ)] with N hR hN
  intro i hi d l r k hk u hud hSize L hL p hp
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G := physicalCompleteGraph N
  have hp₀ : 0≤p := by
    have hEnd := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
    change (N:ℝ)^(1/2:ℝ)≤(N.choose 2:ℝ)-3*(lowerCommonSteps N:ℝ) at hEnd
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
    change 0≤degreeAuxMass N i/degreeAuxMass N 0
    simp only [degreeAuxMass,Nat.cast_zero,mul_zero,sub_zero]
    exact div_nonneg (by linarith only [hEnd,hiR,Real.rpow_nonneg (Nat.cast_nonneg N) (1/2:ℝ)])
      (Nat.cast_nonneg _)
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*(L:ℝ)^(u-1)
  have hB : 0≤B := by unfold B; positivity
  let X : Finset (DegreeGateForkPlanCode k (l-k) (r-k)) := univ
  let Q := degreeGateRepeatPatterns l r k
  let F := fun D (j : DegreeGateRepeatPattern l r k) H =>
    offNativeMinimalTwoExtraPacket equal N d A H l r k D j
  refine (degree_gate_guarded_mean_finset_biUnion A good G i 0 X
    (fun D H=>Q.biUnion (fun j=>F D j H))).trans ?_
  calc
    _ ≤ ∑ D∈X,((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^6*(2*(d:ℝ)+2)^2*B := by
      apply Finset.sum_le_sum
      intro D _
      refine (degree_gate_guarded_mean_finset_biUnion A good G i 0 Q (F D)).trans ?_
      calc
        _ ≤ ∑ j∈Q,((u:ℝ)+2)^6*(2*(d:ℝ)+2)^2*B := by
          exact Finset.sum_le_sum fun j hj=>hR i hi d l r k D j hj hud hSize L hL hp
        _ = (Q.card:ℝ)*(((u:ℝ)+2)^6*(2*(d:ℝ)+2)^2*B) := by simp
        _ ≤ _ := by
          have hCard : (Q.card:ℝ)≤((l+1)*(r+1)*u:ℕ) := by
            exact_mod_cast degree_gate_repeat_patterns_card l r k
          exact (mul_le_mul_of_nonneg_right hCard (by unfold B; positivity)).trans_eq (by ring)
    _ ≤ _ := by
      have hX : (X.card:ℝ)≤(2:ℝ)^(u+1) := by
        have hEq : k+(l-k)+(r-k)=u := by omega
        have hCard : X.card=2^(u+1) := by
          simp only [X,Finset.card_univ,degree_gate_fork_plan_code_count,hEq,pow_succ]
        exact_mod_cast hCard.le
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq ?_
      unfold B
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

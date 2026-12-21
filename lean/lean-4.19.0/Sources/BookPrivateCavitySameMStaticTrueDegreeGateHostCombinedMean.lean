module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem degree_gate_combined_sector_guarded_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ l r k : ℕ, k≤l →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateMarkedSectorImage N (physicalCompleteOffers N) G l r k).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        2^(u+1) * (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u) := by
  filter_upwards [degree_gate_injective_sector_guarded_mean hc hca hcw hcm K,
    degree_gate_repeated_sector_guarded_mean hc hca hcw hcm K] with N hI hR
  intro h hh l r k hk u hSize L hL p hp
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G := physicalCompleteGraph N
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u
  have hB : 0≤B := by dsimp [B]; positivity
  let X := (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k)))
  let Q := degreeGateRepeatPatterns l r k
  let inj := fun D H => degreeGateInjectiveSectorImage N A H l r k D
  let rep := fun D (j : DegreeGateRepeatPattern l r k) H =>
    degreeGateRepeatedSectorImage N A H l r k j.1.val j.2.1.val j.2.2.val D
  let score := fun D H => inj D H ∪ (Q.biUnion fun j=>rep D j H)
  have hS : k+(l-k)+(r-k)=u := by dsimp [u]; omega
  have hI' (D : DegreeGateForkPlanCode k (l-k) (r-k)) :
      guardedHostMean A good (fun H => ((inj D H).card:ℝ)) h 0 G ≤ ((u:ℝ)+2)^2*B := by
    have hM := hI h hh l r k D
    dsimp only at hM
    rw [hS] at hM
    refine (hM hSize).trans ?_
    dsimp [B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp u) (by positivity)) (by positivity)
  have hR' (D : DegreeGateForkPlanCode k (l-k) (r-k)) :
      guardedHostMean A good (fun H => ((Q.biUnion fun j => rep D j H).card:ℝ)) h 0 G ≤
        ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3*B := by
    refine (degree_gate_guarded_mean_finset_biUnion A good G h 0 Q (rep D)).trans ?_
    calc
      _ ≤ ∑ j∈Q, ((u:ℝ)+2)^3*B := by
        apply sum_le_sum
        intro j hj
        exact hR h hh l r k D j hj hSize L hL hp
      _ = (Q.card:ℝ)*(((u:ℝ)+2)^3*B) := by simp
      _ ≤ _ := by
        have hCard : (Q.card:ℝ) ≤ ((l+1)*(r+1)*u:ℕ) := by
          exact_mod_cast degree_gate_repeat_patterns_card l r k
        exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)
  refine (degree_gate_guarded_mean_finset_biUnion A good G h 0 X score).trans ?_
  calc
    _ ≤ ∑ D∈X, (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3)*B := by
      apply sum_le_sum
      intro D _
      refine (degree_gate_guarded_mean_finset_union A good G h 0 (inj D) (fun H => Q.biUnion fun j=>rep D j H)).trans ?_
      nlinarith only [add_le_add (hI' D) (hR' D)]
    _ = _ := by
      have hX : X.card=2^(u+1) := by
        change Fintype.card (DegreeGateForkPlanCode k (l-k) (r-k))=_
        rw [degree_gate_fork_plan_code_count,hS,pow_succ]
      rw [sum_const, nsmul_eq_mul, hX]
      norm_num [Nat.cast_pow,Nat.cast_ofNat]
      dsimp [B]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

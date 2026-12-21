module

public import TrueFourCycleLongInjectiveTrunkRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_true_trunk_count
    (N : ℕ) (hN : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (B : ℕ) (CLo CHi : ℝ) (hLo : 0≤CLo) (hHi : 0≤CHi)
    (hLow : CLo≤sharedBFLD N z.index*(1-longInjectiveDelta N z.index)-B-1)
    (hHigh : sharedBFLD N z.index*(1+longInjectiveDelta N z.index)≤CHi)
    (k : ℕ) (e : Edge) (he : e∈z.graph) (p : Option Offer) (Old : Finset ℕ)
    (hOld : Old.card+k≤B) :
    let T := liveProposals (physicalCompleteOffers N) z.graph
    let C := ((longInjectiveLastBirthRoster T k e p Old).card:ℝ)
    CLo*(2*CLo)^k≤C ∧ C≤CHi*(2*CHi)^k := by
  intro T C
  have H := longInjective_actual_live_row hN z hi hz hStripe
  have rows (f : Edge) (hf : f∈z.graph) (p : Option Offer) (Old : Finset ℕ) (hB : Old.card≤B) :
      CLo≤((longInjectiveTrunkOffers T f p Old).card:ℝ) ∧
      ((longInjectiveTrunkOffers T f p Old).card:ℝ)≤CHi := by
    have HR := longInjective_trunk_accepted_row N hN z hi hz hStripe f hf p Old
    have hC : (Old.card:ℝ)≤B := by exact_mod_cast hB
    exact ⟨by linarith only [hLow,HR.1,hC],HR.2.trans hHigh⟩
  change CLo*(2*CLo)^k≤((longInjectiveLastBirthRoster T k e p Old).card:ℝ) ∧
    ((longInjectiveLastBirthRoster T k e p Old).card:ℝ)≤CHi*(2*CHi)^k
  induction k generalizing e p Old with
  | zero =>
    simpa [longInjectiveLastBirthRoster] using rows e he p Old (by omega)
  | succ k hm =>
    let S := longInjectiveTrunkSteps T e p Old
    have hc : (S.card:ℝ)=2*((longInjectiveTrunkOffers T e p Old).card:ℝ) := by
      exact_mod_cast longInjective_trunk_step_count T e p Old (H.2.2.2.1 e he).1
    have hcLo : 2*CLo≤(S.card:ℝ) := by rw [hc]; linarith only [(rows e he p Old (by omega)).1]
    have hcHi : (S.card:ℝ)≤2*CHi := by rw [hc]; linarith only [(rows e he p Old (by omega)).2]
    rw [longInjective_trunk_extension_count]
    push_cast
    have hEach (s : Offer×Edge) (hs : s∈S) :
        let C := ((longInjectiveLastBirthRoster T k s.2 (some s.1)
          (insert (degreeGateThird e s.1) Old)).card:ℝ)
        CLo*(2*CLo)^k≤C ∧ C≤CHi*(2*CHi)^k := by
      obtain ⟨hType,hChild⟩ := (longInjective_trunk_step_mem T e p Old s).mp hs
      have hLive : s.2∈z.graph := longInjective_true_offer_edge_live N z.graph s.1
        (mem_filter.mp (mem_filter.mp hType).1).1 s.2
        (List.mem_toFinset.mp (mem_erase.mp hChild).2)
      have hCard := card_insert_le (degreeGateThird e s.1) Old
      exact hm s.2 hLive (some s.1) _ (by omega)
    constructor
    · calc
        _ ≤ (S.card:ℝ)*(CLo*(2*CLo)^k) := by
          rw [pow_succ,show CLo*((2*CLo)^k*(2*CLo))=(2*CLo)*(CLo*(2*CLo)^k) by ring]
          exact mul_le_mul_of_nonneg_right hcLo (by positivity)
        _ = ∑ _∈S,CLo*(2*CLo)^k := by simp [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum (fun s hs=>(hEach s hs).1)
    · calc
        _ ≤ ∑ _∈S,CHi*(2*CHi)^k := sum_le_sum (fun s hs=>(hEach s hs).2)
        _ = (S.card:ℝ)*(CHi*(2*CHi)^k) := by simp [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          rw [pow_succ,show CHi*((2*CHi)^k*(2*CHi))=(2*CHi)*(CHi*(2*CHi)^k) by ring]
          exact mul_le_mul_of_nonneg_right hcHi (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleFreshShortBackwardsActualWord
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_short_actual_backwards_time_debt
    (N i : ℕ) (G : Graph) (hG : offDeepWheelGood N i G)
    (M K : ℕ) (s₀ : OffFreshBackwardState G) (hCap : s₀.2.card+K≤M)
    (hD : 0<wheelCutDensity N (lowerCommonM₀ N) i)
    (S t : ℝ) (ht : 0≤t ∧ t≤S)
    (hSmall : 2*(N:ℝ)^(-offDeepA)*S≤1) :
    let D := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(Finset.mem_filter.mp h).2
    ∀ A : ℕ→Finset (List (OffFreshBackwardMove G T)),
    (∀ k≤K,∀ w∈A k,w.length=k ∧ offFreshActualBackwardLegal hw s₀ w ∧
      ∃ j<k,offFreshActualBadLabelAt s₀ w j) →
    (∑ k∈Finset.range (K+1),(t^k/(k.factorial:ℝ))*((A k).card/D^k)) ≤
      ((M:ℝ)/D)*((2*(1+δ)*t)*Real.exp 1*Real.exp (2*t)) := by
  intro D δ T hw A hA
  let F := offFreshShortBackwardOrdinary G T hw
  let B := offFreshShortBackwardForbidden G T hw M
  let rate (k j : ℕ) : ℝ :=
    (offFreshBackwardTaggedCount F B offFreshShortBackwardEnroll k j s₀:ℝ)/D^k
  have hRate (k : ℕ) (_hk : k≤K) (j : ℕ) (hj : j<k) :
      rate k j≤(2*(M:ℝ)/D)*(2*(1+δ))^(k-1) :=
    off_fresh_short_native_backward_tag_payment N i G hG M k j hj s₀ hD
  have hA' (k : ℕ) (hk : k≤K) : ((A k).card:ℝ)/D^k≤∑ j∈Finset.range k,rate k j := by
    have hh := off_fresh_backward_actual_invalid_roster_card F B offFreshShortBackwardEnroll k s₀ (A k)
      (fun w hw' => by
        obtain ⟨hWL,hLegal,j,hj,hBad⟩ := hA k hk w hw'
        refine ⟨hWL,j,hj,off_fresh_short_actual_bad_label_tag_accept hw M w s₀ j ?_ hLegal hBad⟩
        omega)
    have hc : ((A k).card:ℝ)≤∑ j∈Finset.range k,
        (offFreshBackwardTaggedCount F B offFreshShortBackwardEnroll k j s₀:ℝ) := by
      exact_mod_cast hh
    unfold rate
    rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right hc (pow_nonneg hD.le _)
  apply le_trans _ (off_fresh_short_forbidden_time_payment rate K (M:ℝ) D δ S t
    (Nat.cast_nonneg _) hD (by unfold δ; positivity) ht hSmall hRate)
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k≤K := by have := Finset.mem_range.mp hk; omega
  exact mul_le_mul_of_nonneg_left (hA' k hk')
    (div_nonneg (pow_nonneg ht.1 _) (by positivity))

end
end JSP960.TrueFourCycle

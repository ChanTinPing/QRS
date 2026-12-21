module

public import BookPrivateCavityWheelHorizon
public import BookSingleSurvivalPrefixExpectation
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators

theorem trackingHit_refined_union (T : Finset Offer) (F : Finset Edge)
    (stop A B : TrackingState → Prop) (n : ℕ) (s : TrackingState) :
    trackingHit T F stop (fun z => A z ∨ B z) n s ≤
      trackingHit T F stop A n s + trackingHit T F (fun z => stop z ∨ A z) B n s := by
  classical
  induction n generalizing s with
  | zero =>
    simp only [trackingHit_zero,trackingBit]
    by_cases ha : A s <;> by_cases hb : B s <;> simp [ha,hb]
  | succ n ih =>
    by_cases ha : A s
    · rw [trackingHit_now T F stop _ _ _ (Or.inl ha),trackingHit_now T F stop A _ _ ha]
      exact le_add_of_nonneg_right (trackingHit_nonneg T F _ _ _ _)
    · by_cases hb : B s
      · rw [trackingHit_now T F stop _ _ _ (Or.inr hb),trackingHit_now T F _ B _ _ hb]
        exact le_add_of_nonneg_left (trackingHit_nonneg T F _ _ _ _)
      · by_cases hs : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
        · rw [trackingHit_stop T F stop _ _ _ (not_or.mpr ⟨ha,hb⟩) hs]
          exact add_nonneg (trackingHit_nonneg T F _ _ _ _) (trackingHit_nonneg T F _ _ _ _)
        · push Not at hs
          rw [trackingHit_go T F stop _ n s (not_or.mpr ⟨ha,hb⟩) hs.1 hs.2,
            trackingHit_go T F stop A n s ha hs.1 hs.2,
            trackingHit_go T F (fun z => stop z ∨ A z) B n s hb
              (not_or.mpr ⟨hs.1,ha⟩) hs.2,← add_div,← Finset.sum_add_distrib]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ih _)) (Nat.cast_nonneg _)

def guardFailure (T : Finset Offer) (good : ℕ → Graph → Prop) (H : ℕ) (z : TrackingState) : Prop :=
  ¬good z.index z.graph ∨
    (z.index < H ∧ ¬(ordinaryChoices T z.graph ∅).Nonempty)

/-- The failed guarded prefix mass equals the actual stopped hitting
probability, charging premature exhaustion as a failure. -/
theorem guarded_unit_prefix_complement (T : Finset Offer)
    (good : ℕ → Graph → Prop) (H n : ℕ) (s : TrackingState) (h : s.index+n=H) :
    guardedQueryMass T ∅ good (fun _ => 1) n s.index s.graph +
      trackingHit T ∅ (fun z => H ≤ z.index) (guardFailure T good H) n s = 1 := by
  classical
  induction n generalizing s with
  | zero =>
    have hi : s.index = H := by omega
    simp [guardedQueryMass,trackingHit_zero,trackingBit,guardFailure,hi]
    split <;> simp_all
  | succ n ih =>
    have hi : s.index < H := by omega
    by_cases hg : good s.index s.graph
    · by_cases hA : (ordinaryChoices T s.graph ∅).Nonempty
      · have hb : ¬guardFailure T good H s := by simp [guardFailure,hg,hA]
        rw [trackingHit_go T ∅ (fun z => H ≤ z.index) _ n s hb (not_le.mpr hi) hA]
        simp only [guardedQueryMass,hg,Finset.notMem_empty,false_implies,true_and,forall_const,ite_true]
        rw [← ordinary_choices_empty_eq_live T s.graph,← add_div,← Finset.sum_add_distrib]
        have hD : ((ordinaryChoices T s.graph ∅).card:ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
        apply (div_eq_iff hD).mpr
        rw [one_mul]
        trans ∑ _a ∈ ordinaryChoices T s.graph ∅, (1:ℝ)
        · apply Finset.sum_congr rfl
          intro a ha
          have hai : (trackingNext T ∅ s a).index+n=H := by simp [trackingNext]; omega
          exact ih _ hai
        · simp
      · have hb : guardFailure T good H s := Or.inr ⟨hi,hA⟩
        have he : liveProposals T s.graph = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (by simpa [ordinary_choices_empty_eq_live] using hA)
        rw [trackingHit_now T ∅ _ _ _ _ hb]
        simp [guardedQueryMass,hg,he]
    · rw [trackingHit_now T ∅ _ _ _ _ (show guardFailure T good H s from Or.inl hg)]
      simp [guardedQueryMass,hg]

/-- If one additional structural test is tracked only until the common
codegree fails, its stopped error still adds to the original guard
failure, on the very same actual trajectory. -/
theorem guarded_unit_prefix_joint_lower (T : Finset Offer)
    (good wheel : ℕ → Graph → Prop) (H : ℕ) (s : TrackingState) (hs : s.index=0)
    {ρ τ : ℝ}
    (hGuard : trackingHit T ∅ (fun z => H ≤ z.index) (guardFailure T good H) H s ≤ ρ)
    (hWheel : trackingHit T ∅ (fun z => H ≤ z.index ∨ guardFailure T good H z)
      (fun z => ¬wheel z.index z.graph) H s ≤ τ) :
    1-ρ-τ ≤ guardedQueryMass T ∅ (fun i g => good i g ∧ wheel i g)
      (fun _ => 1) H s.index s.graph := by
  have he : guardFailure T (fun i g => good i g ∧ wheel i g) H =
      fun z => guardFailure T good H z ∨ ¬wheel z.index z.graph := by
    funext z
    apply propext
    unfold guardFailure
    tauto
  have hc := guarded_unit_prefix_complement T (fun i g => good i g ∧ wheel i g) H H s (by omega)
  rw [he] at hc
  have hh := trackingHit_refined_union T ∅ (fun z => H ≤ z.index)
    (guardFailure T good H) (fun z => ¬wheel z.index z.graph) H s
  exact (show _ ≤ _ by linarith only [hc,hh,hGuard,hWheel])

def wheelGuard (N H R : ℕ) (m₀ η : ℝ) (i : ℕ) (g : Graph) : Prop :=
    H < i ∨ ∀ (u : Fin N) (r : ℕ), r ≤ R →
      ((motifLive (Finset.univ : Finset (WheelEmbedding N r u.1))
        wheelRequired g).card:ℝ) < (1+η)*(wheelCutDensity N m₀ i)^(r+3)

theorem guarded_unit_prefix_wheel_lower
    (N H R : ℕ) (T : Finset Offer) (good : ℕ → Graph → Prop)
    (ξ : ℕ → ℝ) (Δ : ℕ → ℕ) (s : TrackingState) (h0 : s.index = 0)
    {m₀ M d δ η L q ρ : ℝ} (hN : 0 < N) (hmf : 0 < wheelCutMass m₀ H)
    (hM : 0 < M) (hd : 0 < d) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : 1 ≤ L) (hlog : Real.log m₀-Real.log (wheelCutMass m₀ H) ≤ L)
    (hFitM : 6*((2*(R+3):ℕ):ℝ) ≤ M) (hFitD : 2*((2*(R+3):ℕ):ℝ) ≤ d)
    (hStep : ∀ i < H,
      M ≤ wheelCutMass m₀ i ∧ d ≤ wheelCutDensity N m₀ i ∧
      0 ≤ ξ i ∧ ξ i ≤ 1/2 ∧ ξ i ≤ δ ∧
      1 ≤ Δ i ∧ (Δ i:ℝ) ≤ 2*wheelCutDensity N m₀ i)
    (hBias : ∀ r ≤ R, wheelLinearConstant r M d δ * L ≤ η/4)
    (hTail : ∀ r ≤ R, 8*wheelQuadraticConstant r*L*(q*Real.log N) ≤ d*η^2)
    (hState : ∀ (z : TrackingState), good z.index z.graph → z.index < H →
      z.graph.Nodup ∧ wheelCutMass m₀ z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset, e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card : ℝ)-wheelCutDensity N m₀ z.index|
          ≤ ξ z.index*wheelCutDensity N m₀ z.index ∧
        (edgeHitChoices (liveProposals T z.graph) e).card ≤ Δ z.index))
    (hGuard : trackingHit T ∅ (fun z => H ≤ z.index) (guardFailure T good H) H s ≤ ρ) :
    1-ρ-(N:ℝ)*(R+1:ℕ)*(N:ℝ)^(-q) ≤ guardedQueryMass T ∅
      (fun i g => good i g ∧ wheelGuard N H R m₀ η i g) (fun _ => 1) H s.index s.graph := by
  apply guarded_unit_prefix_joint_lower T good _ H s h0 hGuard
  have hh := wheel_upper_joint_horizon N H R T (guardFailure T good H) ξ Δ s h0 hN hmf
    hM hd hδ hη0 hη1 hL hlog hFitM hFitD hStep hBias hTail
    (fun z hz hi => hState z (by
      by_contra h
      exact hz (Or.inl h)) hi)
  have hstop : (fun z : TrackingState => guardFailure T good H z ∨ H ≤ z.index) =
      (fun z => H ≤ z.index ∨ guardFailure T good H z) := by
    funext z
    exact propext or_comm
  rw [hstop] at hh
  refine (trackingHit_mono T ∅ (fun z => H ≤ z.index ∨ guardFailure T good H z) _ _ ?_ H s).trans hh
  intro z hz
  unfold wheelGuard at hz
  push Not at hz
  obtain ⟨hi,u,r,hr,hw⟩ := hz
  exact ⟨u,r,hr,hi,hw⟩

end JSP960.BookPrivateCavity


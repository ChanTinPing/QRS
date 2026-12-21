module

public import BookPrivateCavityBFLStripeBootstrap
public import BookPrivateCavityBFLForwardNoiseInitial
public import RemovalTerminalLawEarlyTrackingBFLRoleStateRatios
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

theorem sharedBFL_word_incoming (w : List LadderLetter) : LadderIncomingTwo (bflWordState w) := by
  have h0 : LadderIncomingTwo emptyLadder := by simp [LadderIncomingTwo,ladderIncoming,emptyLadder]
  unfold bflWordState
  cases H : ladderRun emptyLadder w with
  | none => exact h0
  | some t =>
    change LadderIncomingTwo t
    exact ladderRun_incoming_two _ _ _
      (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) h0 H

theorem sharedBFL_oriented_score_append {N : ℕ} (M : ℕ) (γ m₀ : ℝ)
    (u : List LadderLetter) (c : LadderLetter) (s t : LadderState)
    (hs : LadderGood s) (ht : LadderGood t) (hrun : ladderRun emptyLadder u=some s)
    (hc : ladderStep s c=some t) (σ : Bool) (a b : Fin N) (z : TrackingState) :
    bflOrientedRawScore M γ m₀ (u++[c]) σ a b z =
      bflStripSign σ*bflNoiseScore t s ht hs a b M γ m₀ z := by
  have hw : ladderRun emptyLadder (u++[c])=some t := by
    rw [ladderRun_append,hrun]
    simp [ladderRun,hc]
  cases σ <;>
    simp only [bflOrientedRawScore,bflSignedLadderLeft,bflSignedLadderRight,List.dropLast_concat,
      Bool.false_eq_true,ite_true,ite_false,bflWordState_of_actual _ _ hrun,
      bflWordState_of_actual _ _ hw,bflStripSign,one_mul,neg_one_mul]
  simp only [bflNoiseScore,neg_sub]

theorem sharedBFL_oriented_low_append (M : ℕ) (u : List LadderLetter) (c : LadderLetter)
    (t : LadderState) (h : ladderRun emptyLadder (u++[c])=some t) :
    bflPhysicalStripLow M (u++[c]) =
      (1-1/(4*(t.edges.card:ℝ)))*bflSignedWeight M (u++[c]).length (escapeCount (u++[c])) := by
  unfold bflPhysicalStripLow
  rw [bflWordState_of_actual _ _ h]

theorem sharedBFL_oriented_low_pos (M : ℕ) (w : List LadderLetter)
    (hw : BFLBoundedWord M w) (hne : w≠[]) : 0<bflPhysicalStripLow M w := by
  obtain ⟨t,ht⟩ := ladderWordAllowed_constructor w hw.1
  have he := (ladder_count_exponents t w ht).2
  have hc := List.length_filter_le (fun a : LadderLetter => a==.escape) w
  change t.edges.card+(w.filter fun a => a==.escape).length=2*w.length at he
  have hL := List.length_pos_iff.mpr hne
  have he' : (1:ℝ)≤t.edges.card := by exact_mod_cast (show 1≤t.edges.card by omega)
  have hD : 1/(4*(t.edges.card:ℝ))<1 := (div_lt_iff₀ (by linarith : 0<4*(t.edges.card:ℝ))).mpr
    (by linarith)
  unfold bflPhysicalStripLow
  rw [bflWordState_of_actual _ _ ht]
  exact mul_pos (sub_pos.mpr hD) (by unfold bflSignedWeight; positivity)

theorem eventually_sharedBFL_oriented_start (M : ℕ) (γ : ℝ) (hγ : γ<1/2+1/(M:ℝ))
    (w : List LadderLetter) (σ : Bool) (hw : BFLBoundedWord M w) (hne : w≠[]) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : Fin N,a≠b →
      bflOrientedRawScore M γ (N.choose 2:ℝ) w σ a b (physicalCompleteTrackingState N)<
        bflPhysicalStripLow M w := by
  let l := bflSignedLadderLeft w σ
  let r := bflSignedLadderRight w σ
  have Hpre := List.dropLast_append_getLast hne
  have hpre : LadderWordAllowed w.dropLast :=
    ladderWordAllowed_prefix w.dropLast [w.getLast hne] (by rw [Hpre]; exact hw.1)
  have hw' := hw.1
  have hL : LadderWordAllowed l := by unfold l bflSignedLadderLeft; split <;> assumption
  have hR : LadderWordAllowed r := by unfold r bflSignedLadderRight; split <;> assumption
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor l hL
  obtain ⟨t,ht⟩ := ladderWordAllowed_constructor r hR
  have H := eventually_bflNoise_initial_score_abs s t l r hs ht M γ (bflPhysicalStripLow M w)
    hγ (sharedBFL_oriented_low_pos M w hw hne)
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with N hHN hN a b hab
  have hm₀ : (0:ℝ)<(N.choose 2:ℝ) := by exact_mod_cast (Nat.choose_pos hN)
  have h := hHN a b hab _ hm₀ (physicalCompleteTrackingState N) rfl (physicalCompleteGraph_pair N)
  unfold bflOrientedRawScore
  change bflNoiseScore (bflWordState l) (bflWordState r) _ _ a b M γ (N.choose 2:ℝ)
    (physicalCompleteTrackingState N) < _
  simp only [bflWordState_of_actual _ _ hs,bflWordState_of_actual _ _ ht]
  exact (le_abs_self _).trans_lt h

end JSP960.BookPrivateCavity


module

public import RemovalTerminalLawEarlyTrackingBFLRoleStateBoot
public import RemovalTerminalLawEarlyTrackingBFLRoleChildBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 1550000 in
theorem bflRole_actual_child_under_strips
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (w : List LadderLetter) (c : LadderLetter)
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hW : BFLBoundedWord M (w++[c])) (hr : ladderRun emptyLadder w=some s)
    (hc : ladderStep s c=some t)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    let S := bflTemplateScale N (p z.index) s
    let q := (N:ℝ)*(p z.index)^c.edgeCount
    let X := (bflRootedCopies t ht.1 N a b z.graph:ℝ)-q*(bflRootedCopies s hs.1 N a b z.graph:ℝ)
    |X|≤bflSignedWeight M (w++[c]).length (escapeCount (w++[c]))*ζ z.index*q*S := by
  have ht' : ladderRun emptyLadder (w++[c])=some t := by rw [ladderRun_append,hr]; simp [ladderRun,hc]
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : 0<bflTemplateScale N (p z.index) s := bflTemplateScale_pos _ _ hN hp _
  have H := bflRole_state_strip_bound hM p ζ z a b hab (w++[c]) hW (by simp) hp hζ hGood
  dsimp only at H ⊢
  simp only [bflPhysicalWordScale,bflPhysicalWordCount,List.dropLast_concat,
    bflWordState_of_actual _ _ ht',bflWordState_of_actual _ _ hr] at H
  rw [bflTemplateScale_step _ _ s t c hs hc, mul_div_cancel_right₀ _ hS.ne'] at H
  simpa only [mul_assoc] using H

theorem bflRole_actual_count_positive_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (w : List LadderLetter) (hW : BFLBoundedWord M w)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hWidth : ζ z.index*(w.length:ℝ)*(3:ℝ)^(3*M)<1)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    0<bflPhysicalWordCount w a b z.graph := by
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : 0<bflPhysicalWordScale N (p z.index) w := bflTemplateScale_pos _ _ hN hp _
  have H := bflRole_actual_all_counts_from_strips hM p ζ z a b hab w hW hp hζ hGood
  have H' := (abs_lt.mp (H.trans_lt hWidth)).1
  have hPos : 0<bflPhysicalWordCount w a b z.graph/bflPhysicalWordScale N (p z.index) w := by
    linarith only [H']
  exact (div_pos_iff.mp hPos).elim And.left (fun h => (lt_asymm hS h.2).elim)

end JSP960.RemovalTerminalLaw

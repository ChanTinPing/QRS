module

public import TrueFourCycleIndependentOffShortActualBackCardPower
public import TrueFourCycleIndependentOffShortActualOrientedToPortsWeight
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Conversely every true backward word with prescribed final resource
is in the exact Finset used in the transition coefficient. -/
theorem off_short_true_back_to_root_mem
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G)
    (W : List (OffFreshBackwardMove G T)) :
    ∀ (s : OffFreshBackwardState G), offFreshActualBackwardLegal hw s W →
      (W.foldl offFreshShortBackwardEnroll s).1=e →
      W∈offShortTrueBackToRoot hw e W.length s := by
  induction W with
  | nil =>
    intro s _ he
    change s.1=e at he
    simp [offShortTrueBackToRoot,he]
  | cons m W ih =>
    intro s hW hEnd
    have hm := off_fresh_short_backward_native_move_mem hw s m hW.1 hW.2.1 hW.2.2.1
    have hV := ih (offFreshShortBackwardEnroll s m) hW.2.2.2 hEnd
    exact Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_image.mpr ⟨W,hV,rfl⟩⟩

theorem off_short_decorated_moves_endpoint
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (D : List (OffNativeTrunkStep G T)) :
    ∀ (s : OffFreshBackwardState G) e,offNativeTrunkChain hw s.1 D e →
      ((D.map OffNativeTrunkStep.move).foldl offFreshShortBackwardEnroll s).1=e := by
  induction D with
  | nil => intro s e h; exact h
  | cons m D ih =>
    intro s e h
    exact ih (offFreshShortBackwardEnroll s m.move) e h.2.2.2.2

/-- The actual decorated compatible chain embeds into the finite
backward roster at its exact port and root, without adding labels.
Its image satisfies the native clean subset used in the relaxation
partition. -/
theorem off_short_actual_compatible_decorated_mem
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (e : CutEdge G) (D : List (OffNativeTrunkStep G T))
    (B J a b : ℕ) (hD : offNativeTrunkChain hw s.1 D e)
    (hLo : B≤D.length) (hHi : D.length+1+a+b≤J)
    (hClean : ∀ i,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) i) :
    D.map OffNativeTrunkStep.move ∈
      (offShortTrueBackToRoot hw e D.length s).filter (fun W=>
        B≤W.length ∧ W.length+1+a+b≤J ∧ ∀ i,¬offFreshActualBadLabelAt s W i) := by
  have hm := off_short_true_back_to_root_mem hw e (D.map OffNativeTrunkStep.move) s
    (off_native_decorated_moves_legal hw D s e hD)
    (off_short_decorated_moves_endpoint hw D s e hD)
  refine Finset.mem_filter.mpr ⟨?_,?_,?_,hClean⟩
  · simpa only [List.length_map] using hm
  · simpa only [List.length_map] using hLo
  · simpa only [List.length_map] using hHi

end
end JSP960.TrueFourCycle

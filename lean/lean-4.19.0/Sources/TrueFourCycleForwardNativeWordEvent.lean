module

public import TrueFourCycleForwardNativeAcceptingWorld
public import TrueFourCycleForwardNativeChargedWord
@[expose] public section

/-! Genuine, raw, bounded-excess forward word. Selecting the actual
accepting replica (not any surviving auxiliary pair) allows support
transfer back to the two original terminal tapes. The choice never
enlarges the independent clock array used for payment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

structure NativeForwardWord {d : ℕ} (os : List Offer) (label : Fin d ≃ OfferType os)
    (i : Fin d) (w : List (ForwardArm×Offer)) where
  inPool : w∈forwardWordChoices os.toFinset w.length ((label i).val,(label i).val)
  noRepeated : (w.map Prod.snd).Nodup
  offPivot : ∀ a∈w,a.2≠(label i).val

namespace NativeForwardWord
variable {d B : ℕ} {os : List Offer} {label : Fin d ≃ OfferType os} {i : Fin d}
variable {w : List (ForwardArm×Offer)} {g : Graph}

def key (W : NativeForwardWord os label i w) : Fin w.length ↪ OfferType os :=
  forwardDecodedKey (label i).val W.inPool W.noRepeated

def caller (W : NativeForwardWord os label i w) (B : ℕ) (hinit : ∀ T∈os,Eligible g T) :
    Fin w.length → Call Unit g os B :=
  forwardDecodedCaller B hinit (label i).val W.inPool

theorem key_away (W : NativeForwardWord os label i w) (j : Fin w.length) :
    (W.key j).val≠(label i).val := W.offPivot _ (List.get_mem _ _)

def world (W : NativeForwardWord os label i w) (_B : ℕ) (_hinit : ∀ T∈os,Eligible g T)
    (_k : ℕ) (r : OfferType os×Bool→ℝ) (a : Fin w.length) : Bool :=
  nativeActualAcceptWorld g label i r (W.key a)

def namedActive (W : NativeForwardWord os label i w) (g : Graph) (r : OfferType os×Bool→ℝ) : Prop :=
  ∀ a : Fin w.length,∃ q∈activeTaggedDeleteTrace (trueFlaggedMark (fun j => (label j).val) i)
    (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r)),(label q.1).val=(W.key a).val

def extras (W : NativeForwardWord os label i w) (B : ℕ) (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (r : OfferType os×Bool→ℝ) : Finset Edge :=
  let P := actualPresentation Unit g os B hinit
  let get := fun a : Fin w.length => twoRawForwardGetter (B:=B) (g:=g) (Root:=Unit)
    (label i).val r (W.world B hinit k r a)
  extraSnapshot P (faceEdges (label i).val) seen
    (forwardPaidCompilation P k (List.ofFn (mixedForwardNamedJob W.key (W.caller B hinit) get)))

def event (W : NativeForwardWord os label i w) (B : ℕ) (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (ξ : ℕ) : Set (OfferType os×Bool→ℝ) :=
  {r | Function.Injective r ∧ (∀ T,r T∈Icc (0:ℝ) 1) ∧
    (∀ right : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r right) k) ∧
    StrictMono (fun a => r (W.key a,false)) ∧
    W.namedActive g r ∧ (W.extras B hinit k seen r).card≤ξ}

theorem chosen_world_passes (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (k : ℕ) (r : OfferType os×Bool→ℝ) (hr : Function.Injective r)
    (hRaw : ∀ world : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r world) k)
    (ha : W.namedActive g r) (a : Fin w.length) :
    (timed (twoRawForwardGetter (label i).val r (W.world B hinit k r a)) catalog nextCall k
      (nextCall (W.caller B hinit a,W.key a)) (r (W.key a,false))).2=true := by
  exact native_active_forward_genuine_accepting_scan hinit hg ho label i r hr k hRaw
    (W.key a) (W.key_away a) (nextCall (W.caller B hinit a,W.key a))
    (forwardDecodedPivot (label i).val W.inPool a)
    (forwardDecodedPivot_mem _ W.inPool a).2
    (forward_decoded_paid_focus B hinit _ W.inPool W.noRepeated a) rfl (ha a)

theorem event_is_covered (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (k : ℕ) (seen : Finset ℕ) (ξ : ℕ)
    (hCanonical : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges (label i).val⊆within seen g.toFinset) :
    W.event B hinit k seen ξ⊆⋃ J∈forwardOmissionChoices w.length (38*ξ),
      forwardRawOmissionFiber (label i).val W.key
        (fun j => nextCall (W.caller B hinit j,W.key j)) (W.world B hinit k) J k := by
  apply true_named_bounded_extra_forward_measure_cover hinit (label i).val W.key W.key_away
    (W.caller B hinit) (W.world B hinit k) k seen ξ hCanonical hSeed
    (forwardDecodedCaller_eligible B hinit _ W.inPool W.noRepeated)
    (forwardDecodedCaller_earlier B hinit _ W.inPool W.noRepeated)
    (g.toFinset,g.toFinset) (fun r => twoClockOrder i (nativeForwardClock label r))
    (trueFlaggedMark (fun j => (label j).val) i) (fun q => (label q.1).val)
  · intro _ _ _
    rfl
  · intro r hr
    obtain ⟨hI,hUnit,hRaw,hSorted,hAct,hEx⟩ := hr
    exact ⟨hI,hSorted,fun a => hUnit (W.key a,false),
      W.chosen_world_passes B hinit hg ho k r hI hRaw hAct,hEx,hAct⟩

theorem row_loss (W : NativeForwardWord os label i w) (r : OfferType os×Bool→ℝ)
    (h : W.namedActive g r) (e : Edge) :
    (incidence (os.toFinset \ (trimOffers os (forwardMixedBan (label i).val W.key)).toFinset) e).card≤3 := by
  apply true_mixed_forward_row_loss_le_three (label i).val W.key (g.toFinset,g.toFinset)
    (twoClockOrder i (nativeForwardClock label r)) (trueFlaggedMark (fun j => (label j).val) i)
    (fun q => (label q.1).val) (fun _ _ => rfl) h

end NativeForwardWord
end
end JSP960.TrueFourCycle

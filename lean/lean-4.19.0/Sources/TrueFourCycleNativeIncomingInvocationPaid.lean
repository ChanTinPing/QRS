module

public import TrueFourCycleNativeCoreRawHereditary
public import BookJointSurvivalRawSupportBound
public import TrueFourCycleNativeEffectiveReadout
public import TrueFourCycleNativePositionalCapture
@[expose] public section

/-! A real invocation of a named gate does not imply that its
child passed. The chronological prefix nevertheless proves that
the *incoming* pair was alive just before that gate. In a clean
preplanted core its two ordinary outside lifetimes therefore both
exceed the selected real mark. This is the repay-at-an-earlier-
occurrence direction used at a cross-replica seam. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

set_option maxHeartbeats 1800000 in
theorem actual_clean_invoked_named_gate_pays_incoming_resources
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (d : ℕ) (u : ℝ) (hUpper : ∀ a,p a<u)
    (hShallow : ∀ e : HostEdge g,
      ¬RawReach (fun a : Address Unit g (trimOffers os ban) B'=>p (thinType ban a.2))
        catalog nextCall (d+1) (outsideSingleCall ban B' e) u)
    (k : ℕ) (hk : d+1≤k) (t : ℝ) (r : Call Root g os B)
    (hNo : ¬RawReach (fun a=>p a.2) catalog nextCall k r t)
    (c : Call Root g os B) (o : Address Root g os B)
    (hPort : ActualCorePort ban c) (hNamed : o.2.val∈ban)
    (pre post : List (Action (Call Root g os B) (Address Root g os B)))
    (hBlock : pre⊆full)
    (hIn : (timed (fun a=>p a.2) catalog nextCall k r t).1=pre++Action.invoke c o::post) :
    ∀ e∈(physicalCall c).focus,p o.2<actualOutsideResourceDeath (g:=g) p ban B' d u e := by
  obtain ⟨hPass,hPrior⟩ := actual_timed_positional_captured_prefix (fun a=>p a.2) catalog nextCall k r t hNo hIn
  have hPrior : (timed (fun a=>p a.2) catalog nextCall k c (p o.2)).1⊆full :=
    fun a ha=>hBlock (hPrior ha)
  cases k with
  | zero => omega
  | succ k =>
    have hTrim := (actual_clean_core_root_exact_split (B':=B') hinit seen seed full roots hCh hCa
      hCanon hAll hR hZero p hp k (p o.2) c hPrior ban hBan hBanInternal).mp hPass |>.1
    exact (stable_actual_trimmed_port_resource_deaths hinit p hp ban d u hShallow (k+1) hk
      c hPort (p o.2) (hUpper o.2) (banned_gate_is_trimmed_good_time p hp ban o.2 hNamed)).mp hTrim

end
end JSP960.TrueFourCycle


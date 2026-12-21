module

public import TrueFourCycleNativeConeInterpreter
public import TrueFourCycleNativePhysicalDeadlines
public import TrueFourCycleEffectivePathExpansion
@[expose] public section

/-! A clean true directed path has the literal effective path Boolean
with outside cutoffs obtained from the actual gate-free bank. The
theorem is pathwise; it does not yet assert independent seeded
lifetimes. Pair splitting is available before assigning replicas. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

/-- A deterministic map from actual calls to the charged finite list.
The next and side death times are read at the next depth, not the
current tested depth. -/
def actualEffectiveSteps (p : OfferType os→ℝ)
    (gate : Call Root g os B→Option (Address Root g os B))
    (life : ℕ→Call Root g os B→ℝ×ℝ) :
    ℕ→Call Root g os B→List EffectivePathStep
  | 0,_ => []
  | k+1,c => match gate c with
    | none => []
    | some o => ⟨p o.2,(life k (nextCall o)).1,(life k (nextCall o)).2⟩ ::
        actualEffectiveSteps p gate life k (nextCall o)

theorem effectiveEndpoint_split_one_step (D mark left side cut : ℝ) (ls : List EffectivePathStep) :
    effectivePathEndpoint D (⟨mark,left,side⟩::ls) cut =
      (decide (cut<D) && !(decide (mark<cut) && effectivePathEndpoint (min left side) ls mark)) := by
  by_cases h : mark<cut <;> by_cases hl : mark<left <;> by_cases hs : mark<side <;>
    cases hb : normalizedEffectivePath ls mark <;>
    simp [effectivePathEndpoint,normalizedEffectivePath,EffectivePathStep.eligible,lt_min_iff,h,hl,hs,hb]

set_option maxHeartbeats 900000 in
theorem namedPathReplay_effective_steps
    (p : OfferType os→ℝ) (ban : Finset Offer)
    (gate : Call Root g os B→Option (Address Root g os B))
    (life : ℕ→Call Root g os B→ℝ×ℝ)
    (routed : Set (Call Root g os B)) (good : ℝ→Prop)
    (hClose : ∀ c∈routed,∀ o,gate c=some o→nextCall o∈routed ∧ good (p o.2))
    (hLife : ∀ k c t,c∈routed → good t →
      (timed (fun a=>p (thinType ban a.2)) catalog nextCall k (trimPhysicalReset ban B' c) t).2 =
        decide (t < min (life k c).1 (life k c).2))
    (k : ℕ) (c : Call Root g os B) (t : ℝ) (hc : c∈routed) (ht : good t) :
    actualNamedPathReplay (B':=B') p ban gate k c t =
      effectivePathEndpoint (min (life k c).1 (life k c).2) (actualEffectiveSteps p gate life k c) t := by
  classical
  induction k generalizing c t with
  | zero =>
    have hb := hLife 0 c t hc ht
    change true = _ at hb
    change true = (decide (t<min (life 0 c).1 (life 0 c).2) && true)
    exact (Bool.and_true _).symm ▸ hb
  | succ k ih =>
    rw [actualNamedPathReplay,actualEffectiveSteps,hLife _ _ _ hc ht]
    cases h : gate c with
    | none =>
      let d := decide (t<min (life (k+1) c).1 (life (k+1) c).2)
      change (if d=true then true else false) = (d && true)
      cases d <;> rfl
    | some o =>
      obtain ⟨hn,htn⟩ := hClose c hc o h
      rw [effectiveEndpoint_split_one_step]
      let d := decide (t<min (life (k+1) c).1 (life (k+1) c).2)
      change (if d=true then if p o.2<t then !(actualNamedPathReplay (B':=B') p ban gate k (nextCall o) (p o.2)) else true else false) =
        (d && !(decide (p o.2<t) && effectivePathEndpoint
          (min (life k (nextCall o)).1 (life k (nextCall o)).2) _ (p o.2)))
      rw [ih _ _ hn htn]
      cases d <;> by_cases hm : p o.2<t <;> simp [hm]

def actualTrimmedDeathPair (p : OfferType os→ℝ) (ban : Finset Offer) (B' : ℕ) (u : ℝ) :
    ℕ→Call Root g os B→ℝ×ℝ
  | 0,_ => (u,u)
  | k+1,c => (actualDeathBound (fun a=>p (thinType ban a)) k (trimPhysicalReset ban B' c) u,u)

theorem actual_trimmed_death_pair_readout
    (p : OfferType os→ℝ) (ban : Finset Offer) (u : ℝ)
    (k : ℕ) (c : Call Root g os B) (t : ℝ) (ht : t<u)
    (hTie : ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠t) :
    (timed (fun a=>p (thinType ban a.2)) catalog nextCall k (trimPhysicalReset ban B' c) t).2 =
      decide (t<min (actualTrimmedDeathPair p ban B' u k c).1 (actualTrimmedDeathPair p ban B' u k c).2) := by
  classical
  cases k with
  | zero => simp [timed,actualTrimmedDeathPair,ht]
  | succ k =>
    apply Bool.eq_iff_iff.mpr
    simp only [actualTrimmedDeathPair,decide_eq_true_eq,lt_min_iff,ht,and_true]
    exact actual_timed_survivors_lt_death_bound (fun a=>p (thinType ban a)) k _ u t ht
      (fun h => by
        obtain ⟨o,_,he,_⟩ := (mem_actual_killer_times (fun a=>p (thinType ban a)) k _ t).mp h
        exact hTie o.2 he)

theorem banned_gate_is_trimmed_good_time
    (p : OfferType os→ℝ) (hp : Function.Injective p) (ban : Finset Offer)
    (o : OfferType os) (hb : o.val∈ban) :
    ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠p o := by
  intro a he
  have hEq := hp he
  have hm := (mem_trim_iff os ban a.val).mp (List.mem_toFinset.mp a.property)
  exact hm.2 (show (thinType ban a).val∈ban from hEq.symm ▸ hb)

set_option maxHeartbeats 1800000 in
theorem actual_clean_named_path_has_effective_readout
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
    (routed : Set (Call Root g os B))
    (gate : Call Root g os B→Option (Address Root g os B))
    (hCatalog : ∀ c∈routed, ∀ o, (o∈catalog c ∧ o.2.val∈ban) ↔ gate c=some o)
    (hClosed : ∀ c∈routed, ∀ o, gate c=some o → nextCall o∈routed)
    (u : ℝ) (hUpper : ∀ a,p a<u) (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hc : c∈routed) (ht : t<u)
    (hTie : ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠t)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall k c t).1⊆full) :
    let life := actualTrimmedDeathPair p ban B' u
    (timed (fun a=>p a.2) catalog nextCall k c t).2 =
      effectivePathEndpoint (min (life k c).1 (life k c).2) (actualEffectiveSteps p gate life k c) t := by
  classical
  intro life
  rw [actual_clean_named_path_replay (B':=B') hinit seen seed full roots hCh hCa hCanon hAll hR hZero
    p hp ban hBan hBanInternal routed gate hCatalog hClosed k t c hc hBlock]
  let good (s : ℝ) := s<u ∧ ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠s
  exact namedPathReplay_effective_steps p ban gate life routed good
    (fun d hd o ho=>⟨hClosed d hd o ho,hUpper o.2,
      banned_gate_is_trimmed_good_time p hp ban o.2 ((hCatalog d hd o).mpr ho).2⟩)
    (fun j d s _ hs=>actual_trimmed_death_pair_readout p ban u j d s hs.1 hs.2)
    k c t hc ⟨ht,hTie⟩

end
end JSP960.TrueFourCycle


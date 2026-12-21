module

public import TrueFourCycleNativeCoreExactSplit
public import TrueFourCycleNativeReachNamedGate
@[expose] public section

/-! The unique next core gate of a clean real caller has the exact
one-step path recursion. If its time is eligible and the private
caller survives, the entire corresponding real child block is
indeed captured; induction need not assume unvisited histories. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem physical_catalog_priorities_strict
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (p : OfferType os→ℝ) (hp : Function.Injective p) (c : Call Root g os B) :
    (ordered (fun a=>p a.2) (catalog c)).Pairwise (fun a b=>a.2<b.2) := by
  let get (a : Address Root g os B) := p a.2
  let ord := ordered get (catalog c)
  have hOrd : ord.Pairwise (fun a b=>a.2≤b.2) := ordered_pairwise get (catalog c)
  have hN₀ : ord.Nodup := by
    apply (List.mergeSort_perm _ _).symm.nodup
    exact (canonical_catalog_nodup_here c).map_on (fun _ _ _ _ h=>congrArg Prod.fst h)
  have hN : (ord.map Prod.snd).Nodup := by
    apply hN₀.map_on
    intro a ha b hb he
    have ha₀ := fst_mem_of_ordered ha
    have hb₀ := fst_mem_of_ordered hb
    have hP : a.1.2=b.1.2 := hp ((ordered_mem_value get (catalog c) a ha).symm.trans
      (he.trans (ordered_mem_value get (catalog c) b hb)))
    exact Prod.ext (Prod.ext ((catalog_mem.mp ha₀).1.trans (catalog_mem.mp hb₀).1.symm) hP) he
  change (ord.map Prod.snd).Pairwise (fun a b=>a≠b) at hN
  rw [List.pairwise_map] at hN
  change ord.Pairwise (fun a b=>a.2<b.2)
  rw [List.pairwise_iff_getElem] at hOrd hN ⊢
  intro a b ha hb h
  exact lt_of_le_of_ne (hOrd a b ha hb h) (hN a b ha hb h)

set_option maxHeartbeats 1800000 in
theorem actual_clean_unique_named_gate_step
    {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p) (k : ℕ) (t : ℝ)
    (c : Call Root g os B)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1 ⊆full)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (o : Address Root g os B) (ho : o∈catalog c) (hO : o.2.val∈ban)
    (hOne : ∀ a∈catalog c,a.2.val∈ban → a=o)
    (hStrict : (ordered (fun a=>p a.2) (catalog c)).Pairwise (fun a b=>a.2<b.2)) :
    let outside := timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) (trimPhysicalReset ban B' c) t
    let child := timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)
    ((timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true ↔
      outside.2=true ∧ (p o.2<t → child.2=false)) ∧
    (outside.2=true → p o.2<t →
      ((Action.invoke c o)::child.1) <+ (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1) := by
  classical
  intro outside child
  constructor
  · rw [actual_clean_core_root_exact_split (B':=B') hinit seen seed full roots hCh hCa hCanon hAll hR
      hZero p hp k t c hBlock ban hBan hBanInternal]
    apply and_congr_right
    intro _
    constructor
    · intro h ht
      exact h o ho hO ht
    · intro h a ha hB ht
      obtain rfl := hOne a ha hB
      exact h ht
  · intro hPass hTime
    let O := Address Root g os B
    let O' := Address Unit g (trimOffers os ban) B'
    let d := trimPhysicalReset ban B' c
    let p₀ (a : O) := p a.2
    let p₁ (a : O') := p (thinType ban a.2)
    let R (z : O) (w : ℝ) := timed p₀ catalog nextCall k (nextCall z) w
    let S (z : O') (w : ℝ) := timed p₁ catalog nextCall k (nextCall z) w
    let ord := ordered p₀ (catalog c)
    let ord' := ordered p₁ (catalog d)
    have hPass' : (timedBatch S d t ord').2=true := hPass
    have hOrdPass := (timedBatch_bit_iff_all_eligible_rejected S d t ord').mp hPass'
    have hSel : (o,p₀ o)∈ord := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem ho)
    have hCap := timedBatch_reaches_selected_if_reached_earlier_reject R c t ord o (p₀ o) hSel hTime hStrict
        (by
          intro z hz hLess hzCap
          have ha := fst_mem_of_ordered hz
          have ht := ordered_mem_value p₀ (catalog c) z hz
          have hB : z.1.2.val∉ban := by
            intro hB
            have he := hOne _ ha hB
            exact hLess.ne (ht.trans (congrArg p₀ he))
          let a : O' := (d,trimmedPresentType ban z.1.2 hB)
          have ha' : a∈catalog d := trimmedNext_root_member ban B' c z.1 ha hB
          have hSub : (R z.1 z.2).1 ⊆full := fun x hx => hBlock
            (List.mem_append_right _ (hzCap.subset (List.mem_cons_of_mem _ hx)))
          have hInvoke : Action.invoke c z.1∈full := hBlock
            (List.mem_append_right _ (hzCap.subset List.mem_cons_self))
          have hMatch := reduced_next_matches ban hinit c d (trimPhysicalReset_match ban B' c)
            z.1 a (List.mem_filter.mpr ⟨ha,decide_eq_true hB⟩) ha'
            (thin_trimmedPresentType ban z.1.2 hB).symm
          have hEq := (preplanted_clean_entered_offcore_trim hinit seen seed full roots hCh hCa hCanon
            hAll hR hZero hInvoke (fun hT => hB ((hBan _ (List.mem_toFinset.mp z.1.2.property)).mpr hT))
            p hp k z.2 hSub ban hBanInternal _ hMatch).2
          have hzEq : z.2=p₁ a := ht
          have hMem : (a,p₁ a)∈ord' := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem ha')
          have hF := hOrdPass (a,p₁ a) hMem (hzEq ▸ hLess.trans hTime)
          exact hEq.trans (hzEq.symm ▸ hF))
    exact hCap.trans (List.sublist_append_right _ _)

end
end JSP960.TrueFourCycle


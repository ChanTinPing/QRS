module

public import TrueFourCycleNativeEnteredOffcoreTrim
public import TrueFourCycleNativeReachedChildReplace
public import TrueFourCycleNativeCoreReset
@[expose] public section

/-! Exact local clean replay: the actual root passes iff the ordinary
trimmed root passes and every timely named-core candidate's actual
child fails. Only physically captured children are synchronized.
No clock on an untested effective child has been conditioned on. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1700000 in
theorem actual_clean_core_root_exact_split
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
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true ↔
      (timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) (trimPhysicalReset ban B' c) t).2=true ∧
      (∀ o∈catalog c,o.2.val∈ban → p o.2<t →
        (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).2=false) := by
  classical
  let O := Address Root g os B
  let O' := Address Unit g (trimOffers os ban) B'
  let d := trimPhysicalReset ban B' c
  let p₀ (a : O) := p a.2
  let p₁ (a : O') := p (thinType ban a.2)
  let R (a : O) (w : ℝ) := timed p₀ catalog nextCall k (nextCall a) w
  let S (a : O') (w : ℝ) := timed p₁ catalog nextCall k (nextCall a) w
  let normal (a : O) (w : ℝ) : List (Action (Call Root g os B) O)×Bool :=
    ([],if h : a.2.val∈ban then (R a w).2
        else (S (d,trimmedPresentType ban a.2 h) w).2)
  let ord := ordered p₀ (catalog c)
  let ord' := ordered p₁ (catalog d)
  let isCore (a : O) := decide (a.2.val∈ban)
  have hi (z : O×ℝ) (hz : z∈ord) : z.1∈catalog c ∧ z.2=p₀ z.1 :=
    ⟨fst_mem_of_ordered hz,ordered_mem_value _ _ _ hz⟩
  have hj (a : O) (ha : a∈catalog c) : (a,p₀ a)∈ord :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem ha)
  have hi' (z : O'×ℝ) (hz : z∈ord') : z.1∈catalog d ∧ z.2=p₁ z.1 :=
    ⟨fst_mem_of_ordered hz,ordered_mem_value _ _ _ hz⟩
  have hj' (a : O') (ha : a∈catalog d) : (a,p₁ a)∈ord' :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem ha)
  have hNorm (z : O×ℝ) (hz : z∈ord) (_ht : z.2<t)
      (hCap : (Action.invoke c z.1::(R z.1 z.2).1)<+(timedBatch R c t ord).1) :
      (normal z.1 z.2).2=(R z.1 z.2).2 := by
    by_cases hB : z.1.2.val∈ban
    · simp only [normal,hB,dite_eq_left]
    · have hInv : Action.invoke c z.1∈full := hBlock
        (List.mem_append_right _ (hCap.subset List.mem_cons_self))
      have hSub : (R z.1 z.2).1 ⊆full := fun a ha=> hBlock
        (List.mem_append_right _ (hCap.subset (List.mem_cons_of_mem _ ha)))
      have hNon := trimmedNext_root_member ban B' c z.1 (hi z hz).1 hB
      have hMatch := reduced_next_matches ban hinit c d (trimPhysicalReset_match ban B' c)
        z.1 (d,trimmedPresentType ban z.1.2 hB)
        (List.mem_filter.mpr ⟨(hi z hz).1,decide_eq_true hB⟩) hNon (thin_trimmedPresentType ban z.1.2 hB).symm
      have hT := (preplanted_clean_entered_offcore_trim hinit seen seed full roots hCh hCa hCanon hAll hR hZero
        hInv (fun h => hB ((hBan _ (List.mem_toFinset.mp z.1.2.property)).mpr h))
        p hp k z.2 hSub ban
        hBanInternal _ hMatch).2
      exact (by simpa only [normal,dite_eq_right hB,R,S,p₀,p₁] using hT.symm)
  change (timedBatch R c t ord).2=true ↔
     (timedBatch S d t ord').2=true ∧ _
  rw [timedBatch_replacement_split_captured R normal c t ord isCore hNorm]
  simp only [timedBatch_bit_iff_all_eligible_rejected,List.mem_filter]
  have hCore :
      (∀ z∈ord, isCore z.1=true → z.2<t → (normal z.1 z.2).2=false) ↔
      (∀ o∈catalog c,o.2.val∈ban → p o.2<t → (R o (p o.2)).2=false) := by
    constructor
    · intro h o ho hB hT
      simpa only [normal,hB,dite_eq_left,p₀] using h (o,p₀ o) (hj o ho) (decide_eq_true hB) hT
    · intro h z hz hB hT
      have h' : z.1.2.val∈ban := of_decide_eq_true hB
      simpa only [normal,h',dite_eq_left,(hi z hz).2,p₀] using h z.1 (hi z hz).1 h'
        (by simpa only [(hi z hz).2,p₀] using hT)
  have hOutside :
      (∀ z∈ord, (!isCore z.1)=true → z.2<t → (normal z.1 z.2).2=false) ↔
      (∀ z∈ord',z.2<t → (S z.1 z.2).2=false) := by
    constructor
    · intro h z hz ht
      have ha := (hi' z hz).1
      have hType := List.mem_map_of_mem (f:=fun a=>thinType ban a.2) ha
      have hBack := (trimCatalog_type_perm ban c d (trimPhysicalReset_match ban B' c)).mem_iff.mpr hType
      obtain ⟨a,ha₀,he⟩ := List.mem_map.mp hBack
      have hB : a.2.val∉ban := of_decide_eq_true (List.mem_filter.mp ha₀).2
      have hD : z.1=(d,trimmedPresentType ban a.2 hB) := Prod.ext
        (catalog_mem.mp ha).1 (Subtype.ext (congrArg (fun T : OfferType os=>T.val) he.symm))
      have hw : z.2=p₀ a := by rw [(hi' z hz).2]; exact congrArg p he.symm
      have hA := h (a,p₀ a) (hj a (List.mem_of_mem_filter ha₀)) (by simp [isCore,hB]) (hw ▸ ht)
      simpa only [normal,dite_eq_right hB,←hD,←hw] using hA
    · intro h z hz hb ht
      have hB : z.1.2.val∉ban := by simpa [isCore] using hb
      let a : O' := (d,trimmedPresentType ban z.1.2 hB)
      have ha : a∈catalog d := trimmedNext_root_member ban B' c z.1 (hi z hz).1 hB
      have hw : z.2=p₁ a := (hi z hz).2
      have hA := h (a,p₁ a) (hj' a ha) (hw ▸ ht)
      simpa only [normal,dite_eq_right hB,hw,a] using hA
  have hN : (∀ z,(z∈ord ∧ (!isCore z.1)=true)→ z.2<t → (normal z.1 z.2).2=false) ↔
       (∀ z∈ord',z.2<t → (S z.1 z.2).2=false) := by
    simpa only [and_imp] using hOutside
  have hC : (∀ z,(z∈ord ∧ isCore z.1=true)→ z.2<t → (normal z.1 z.2).2=false) ↔
       (∀ o∈catalog c,o.2.val∈ban → p o.2<t → (R o (p o.2)).2=false) := by
    simpa only [and_imp] using hCore
  rw [hN,hC,and_comm]

end
end JSP960.TrueFourCycle


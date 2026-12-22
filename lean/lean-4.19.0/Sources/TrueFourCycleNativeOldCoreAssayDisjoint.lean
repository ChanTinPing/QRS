module

public import TrueFourCycleNativePositiveCorePrune
public import BookJointSurvivalZeroCanonical
@[expose] public section

/-! Complete positive assays extracted from the real clean stopped
record are jointly disjoint after the complete named core is
removed. Different jobs may select different replica clocks; raw
types are disjoint even before the selector is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def validTimedAction {O C : Type*} (catalog : C→List O) : Action C O→Prop
  | .read c o => o∈catalog c
  | .invoke c o => o∈catalog c

theorem timed_word_every_action_has_catalogue_owner
    {O C V : Type*} [LinearOrder V] (get : O→V) (catalog : C→List O) (next : O→C)
    (k : ℕ) (r : C) (t : V) :
    ∀ a∈(timed get catalog next k r t).1,validTimedAction catalog a := by
  induction k generalizing r t with
  | zero => simp [timed]
  | succ k ih =>
    let child (o : O) (v : V) := timed get catalog next k (next o) v
    have hBatch (ls : List (O×V)) (hM : ∀ z∈ls,z.1∈catalog r) :
        ∀ a∈(timedBatch child r t ls).1,validTimedAction catalog a := by
      induction ls with
      | nil => simp [timedBatch]
      | cons z zs hZ =>
        obtain ⟨o,v⟩ := z
        by_cases hT : v<t
        · cases hB : (child o v).2
          · simp only [timedBatch,hT,ite_true,hB,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
            rintro a (rfl|ha|ha)
            · exact hM _ List.mem_cons_self
            · exact ih (next o) v a ha
            · exact hZ (fun z hz=>hM z (List.mem_cons_of_mem _ hz)) a ha
          · simp only [timedBatch,hT,ite_true,hB,List.mem_cons]
            rintro a (rfl|ha)
            · exact hM _ List.mem_cons_self
            · exact ih (next o) v a ha
        · simp only [timedBatch,hT,ite_false]
          exact hZ (fun z hz=>hM z (List.mem_cons_of_mem _ hz))
    simp only [timed,List.mem_append]
    intro a ha
    rcases ha with ha|ha
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
      exact ho
    · exact hBatch _ (fun _ h=>fst_mem_of_ordered h) a ha

set_option maxHeartbeats 2000000 in
theorem actual_clean_paid_core_trimmed_assays_read_disjoint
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
    (p q : OfferType os→ℝ) (hp : Function.Injective p) (hq : Function.Injective q)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (k l : ℕ) (t s : ℝ) (c d : Call Root g os B)
    (hcS : (physicalCall c).focus⊆seed) (hdS : (physicalCall d).focus⊆seed)
    (hDisj : Disjoint (physicalCall c).focus (physicalCall d).focus)
    (hBlock₁ : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1⊆full)
    (hBlock₂ : (timed (fun a=>q a.2) catalog nextCall (l+1) d s).1⊆full)
    (hPass₁ : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true)
    (hPass₂ : (timed (fun a=>q a.2) catalog nextCall (l+1) d s).2=true) :
    let x := timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) (trimPhysicalReset ban B' c) t
    let y := timed (fun a=>q (thinType ban a.2)) catalog nextCall (l+1) (trimPhysicalReset ban B' d) s
    x.2=true ∧ y.2=true ∧
      Disjoint ((reads x.1).map (fun a=>a.2.val)).toFinset ((reads y.1).map (fun a=>a.2.val)).toFinset := by
  classical
  intro x y
  let P := actualPresentation Root g os B hinit
  let u := timed (fun a=>p a.2) (trimCatalog ban) nextCall (k+1) c t
  let v := timed (fun a=>q a.2) (trimCatalog ban) nextCall (l+1) d s
  obtain ⟨hU,hX⟩ := actual_clean_successful_core_trim_is_captured_subword hinit seen seed full roots hCh hCa
    hCanon hAll hR hZero p hp ban hBan hBanInternal k t c hBlock₁ hPass₁
  obtain ⟨hV,hY⟩ := actual_clean_successful_core_trim_is_captured_subword hinit seen seed full roots hCh hCa
    hCanon hAll hR hZero q hq ban hBan hBanInternal l s d hBlock₂ hPass₂
  have hT₁ := timed_trim_reset ban hinit p hp (k+1) t c (trimPhysicalReset ban B' c)
    (trimPhysicalReset_match ban B' c)
  have hT₂ := timed_trim_reset ban hinit q hq (l+1) s d (trimPhysicalReset ban B' d)
    (trimPhysicalReset_match ban B' d)
  refine ⟨hT₁.2.symm.trans hX,hT₂.2.symm.trans hY,?_⟩
  have hGive₁ := hT₁.1.map (fun a=>a.val)
  have hGive₂ := hT₂.1.map (fun a=>a.val)
  simp only [List.map_map,Function.comp_def] at hGive₁ hGive₂
  change ((reads u.1).map fun a=>a.2.val).Perm ((reads x.1).map fun a=>a.2.val) at hGive₁
  change ((reads v.1).map fun a=>a.2.val).Perm ((reads y.1).map fun a=>a.2.val) at hGive₂
  have hQ (get : Address Root g os B→ℝ) (fuel : ℕ) (r : Call Root g os B) (w : ℝ)
      (a : Action (Call Root g os B) (Address Root g os B))
      (ha : a∈(timed get (trimCatalog ban) nextCall fuel r w).1) :
      validTimedAction (trimCatalog ban) a :=
    timed_word_every_action_has_catalogue_owner get (trimCatalog ban) nextCall fuel r w a ha
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hNC := disjoint_preplanted_attachments_no_shared_raw_type P hHost hCh hCa hCanon hAll hR
    os.toFinset ban (fun T hT=>List.mem_toFinset.mpr hT) (fun T hT=>(hBan T hT).symm) hZero
    (physicalCall c).focus (physicalCall d).focus hcS hdS hDisj u.1 v.1
    (fun a ha=>hBlock₁ (hU.subset ha)) (fun a ha=>hBlock₂ (hV.subset ha)) c d
    (Finset.Subset.refl _) (Finset.Subset.refl _)
    (timed_causal _ _ _ _ _ _ _ rfl) (timed_causal _ _ _ _ _ _ _ rfl)
    (fun c a ha=>of_decide_eq_true (List.mem_filter.mp (hQ _ _ _ _ (.invoke c a) ha)).2)
    (fun c a ha=>of_decide_eq_true (List.mem_filter.mp (hQ _ _ _ _ (.invoke c a) ha)).2)
  rw [Finset.disjoint_left]
  intro a hA hB
  obtain ⟨a₁,hA₁,hEq₁⟩ := List.mem_map.mp (hGive₁.mem_iff.mpr (List.mem_toFinset.mp hA))
  obtain ⟨a₂,hA₂,hEq₂⟩ := List.mem_map.mp (hGive₂.mem_iff.mpr (List.mem_toFinset.mp hB))
  obtain ⟨c₁,hR₁⟩ := mem_reads_iff.mp hA₁
  obtain ⟨c₂,hR₂⟩ := mem_reads_iff.mp hA₂
  have hBan₁ : a₁.2.val∉ban :=
    of_decide_eq_true (List.mem_filter.mp (hQ _ _ _ _ (.read c₁ a₁) hR₁)).2
  exact hNC c₁ a₁ hR₁ hBan₁ c₂ a₂ hR₂ (hEq₁.trans hEq₂.symm)

end
end JSP960.TrueFourCycle


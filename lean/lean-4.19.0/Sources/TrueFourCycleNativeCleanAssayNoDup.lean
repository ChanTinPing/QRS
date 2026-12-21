module

public import TrueFourCycleNativeTrimmedTraceZero
public import TrueFourCycleNativeOldCoreAssayDisjoint
@[expose] public section

/-! Within one requested positive cut assay there is also no
raw-type duplication. We do not infer it from pairwise
cross-assay disjointness. The restricted physical presentation
inherits zero extras and the checked logical address cap. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits JSP960.BookSingleSurvival.VisitUnique
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def subcataloguePresentation
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (ban : Finset Offer) : Presentation O C g (trimOffers os ban) where
  data := P.data
  kind := P.kind
  next := P.next
  catalog := fun c=>(P.catalog c).filter (fun o=>decide (P.kind o∉ban))
  focusInHost := P.focusInHost
  sound := by
    intro c o ho
    obtain ⟨hO,hB⟩ := List.mem_filter.mp ho
    exact ⟨(mem_trim_iff os ban (P.kind o)).mpr ⟨(P.sound c o hO).1,of_decide_eq_true hB⟩,
      (P.sound c o hO).2⟩
  complete := by
    intro c T hT hCand
    obtain ⟨hT₁,hT₂⟩ := (mem_trim_iff os ban T).mp hT
    obtain ⟨o,ho,hEq⟩ := P.complete c T hT₁ hCand
    exact ⟨o,List.mem_filter.mpr ⟨ho,decide_eq_true (hEq.symm ▸ hT₂)⟩,hEq⟩
  childFocus := fun c o ho=>P.childFocus c o (List.mem_of_mem_filter ho)
  childParent := fun c o ho=>P.childParent c o (List.mem_of_mem_filter ho)

theorem word_unique_caller_implies_read_addresses_nodup
    {O C : Type*} (catalog : C→List O)
    (hOwn : ∀ c d o,o∈catalog c → o∈catalog d → c=d)
    (ls : List (Action C O)) (hN : ls.Nodup)
    (hCat : ∀ a∈ls,validTimedAction catalog a) :
    (reads ls).Nodup := by
  induction ls with
  | nil => simp [reads]
  | cons a ls ih =>
    have hT := ih (List.nodup_cons.mp hN).2 (fun z hz=>hCat z (List.mem_cons_of_mem _ hz))
    cases a with
    | invoke _ _ => exact hT
    | read c o =>
      apply List.nodup_cons.mpr
      refine ⟨?_,hT⟩
      intro ho
      obtain ⟨d,hd⟩ := mem_reads_iff.mp ho
      have hEq := hOwn c d o (hCat _ List.mem_cons_self) (hCat _ (List.mem_cons_of_mem _ hd))
      exact (List.nodup_cons.mp hN).1 (hEq.symm ▸ hd)

set_option maxHeartbeats 2350000 in
theorem actual_clean_paid_core_trimmed_assay_reads_nodup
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
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (k : ℕ) (t : ℝ) (c : Call Root g os B)
    (hDepth : (k+1)+c.history.back.length≤B+1)
    (hcS : (physicalCall c).focus⊆seed)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1⊆full)
    (hPass : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true) :
    let x := timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) (trimPhysicalReset ban B' c) t
    x.2=true ∧ ((reads x.1).map (fun a=>a.2.val)).Nodup := by
  classical
  intro x
  let P := actualPresentation Root g os B hinit
  let Q := subcataloguePresentation P ban
  let get (a : Address Root g os B) := p a.2
  let u := timed get (trimCatalog ban) nextCall (k+1) c t
  obtain ⟨hU,hX⟩ := actual_clean_successful_core_trim_is_captured_subword hinit seen seed full roots hCh hCa
    hCanon hAll hR hZero p hp ban hBan hBanInternal k t c hBlock hPass
  have hT := timed_trim_reset ban hinit p hp (k+1) t c (trimPhysicalReset ban B' c)
    (trimPhysicalReset_match ban B' c)
  refine ⟨hT.2.symm.trans hX,?_⟩
  have hCN := canonicalVisits_nodup c (k+1) t get hDepth
  have he := congrArg Prod.fst (timed_forget get catalog nextCall (k+1) c t)
  change ((timed get catalog nextCall (k+1) c t).1.map forgetCaller)=(canonicalVisits c (k+1) t get).1 at he
  have hNodup : u.1.Nodup := hU.nodup ((he.symm ▸ hCN).of_map _)
  have hQ (a : Action (Call Root g os B) (Address Root g os B)) (ha : a∈u.1) :
      validTimedAction (trimCatalog ban) a :=
    timed_word_every_action_has_catalogue_owner get (trimCatalog ban) nextCall (k+1) c t a ha
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  have hOff (d : Call Root g os B) (a : Address Root g os B) (ha : Action.invoke d a∈u.1) :
      ¬faceEdges a.2.val⊆seed := by
    intro hBad
    exact (of_decide_eq_true (List.mem_filter.mp (hQ _ ha)).2)
      ((hBan _ (List.mem_toFinset.mp a.2.property)).mpr hBad)
  have hExtra : extraSnapshot Q seed seen u.1=∅ :=
    true_clean_offcore_subscan_inherits_zero_extra P hHost hCh hCa hCanon hAll hR
      os.toFinset (fun T hT=>List.mem_toFinset.mpr hT) hZero u.1
      (fun a ha=>hBlock (hU.subset ha)) hOff
  have hFocus : coversFocus seen (Q.data c).focus := by
    intro e he
    have hE : e∈within seen g.toFinset := hAll.symm ▸ hcS he
    exact (Finset.mem_filter.mp hE).2
  have hEnable (d : Call Root g os B) (a : Address Root g os B) (ha : a∈Q.catalog d) :
      enabled seed (Q.kind a)=true := by
    have ha' : a∈trimCatalog ban d := ha
    have haB : a.2.val∉ban := of_decide_eq_true (List.mem_filter.mp ha').2
    exact (preplanted_enabled_or_inside P seed seen hHost hAll _ (List.mem_toFinset.mp a.2.property)).resolve_right
      (fun h=>haB ((hBan _ (List.mem_toFinset.mp a.2.property)).mpr h))
  have hUnique := zero_extra_physical_reads_unique Q
    (fun T hT=>hHost T ((mem_trim_iff os ban T).mp hT).1)
    (timed_safe Q get (k+1) c t seen hFocus)
    (timed_causal get Q.catalog Q.next (k+1) c t ({c},∅) rfl)
    hCanon hSeed hEnable
    (fun d a b ha hb hE=>Prod.ext
      ((catalog_mem.mp (List.mem_of_mem_filter ha)).1.trans (catalog_mem.mp (List.mem_of_mem_filter hb)).1.symm)
      (Subtype.ext hE))
    (fun d hd=>hd.symm ▸ hFocus)
    (fun d hd e he hNe=>False.elim (hNe (hd.trans he.symm)))
    hExtra hNodup
  have hAddr := word_unique_caller_implies_read_addresses_nodup (trimCatalog ban)
    (fun d e a hd he=>(catalog_mem.mp (List.mem_of_mem_filter hd)).1.symm.trans
      (catalog_mem.mp (List.mem_of_mem_filter he)).1) u.1 hNodup hQ
  have hRead : ((reads u.1).map (fun a=>a.2.val)).Nodup := by
    apply hAddr.map_on
    intro a ha b hb hE
    obtain ⟨d,hd⟩ := mem_reads_iff.mp ha
    obtain ⟨e,he⟩ := mem_reads_iff.mp hb
    exact congrArg Prod.snd (hUnique d a e b hd he hE)
  have hMap := hT.1.map (fun a=>a.val)
  simp only [List.map_map,Function.comp_def] at hMap
  change ((reads u.1).map (fun a=>a.2.val)).Perm ((reads x.1).map (fun a=>a.2.val)) at hMap
  exact hMap.nodup hRead

end
end JSP960.TrueFourCycle


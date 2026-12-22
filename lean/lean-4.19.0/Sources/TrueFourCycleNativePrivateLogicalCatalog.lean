module

public import TrueFourCycleNativePrivateLogicalReroot
@[expose] public section

/-! Exact private catalogue correspondence for a scoped caller.
An outside face hitting two planted resources would have all three
vertices in the induced seed and would not be an outside face.
After the first ordinary invocation, the normalizer only changes
the historical label word. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem outside_face_has_unique_planted_resource
    {seed : Finset Edge} {seen : Finset ℕ} (hAll : within seen g.toFinset=seed)
    {T : Offer} (hHost : faceEdges T⊆g.toFinset) (hOutside : ¬faceEdges T⊆seed)
    {a b : Edge} (ha : a∈seed) (hb : b∈seed) (haT : a∈faceEdges T) (hbT : b∈faceEdges T) :
    a=b := by
  by_contra hNe
  have hA := (Finset.mem_filter.mp (show a∈within seen g.toFinset from hAll.symm ▸ ha)).2
  have hB := (Finset.mem_filter.mp (show b∈within seen g.toFinset from hAll.symm ▸ hb)).2
  have hV := two_focus_resources_enroll_face haT hbT hNe hA.1 hA.2 hB.1 hB.2
  apply hOutside
  intro e he
  have hE := face_edge_endpoints he
  have hI : e∈within seen g.toFinset := Finset.mem_filter.mpr ⟨hHost he,hV hE.1,hV hE.2⟩
  exact hAll ▸ hI

theorem actual_catalog_caller_history_head
    (hinit : ∀ T∈os,Eligible g T)
    {roots : Set (Call Root g os B)} {xs : List (Action (Call Root g os B) (Address Root g os B))}
    (hc : Causal (nextCall (Root:=Root) (g:=g) (os:=os) (L:=B)) (roots,∅) xs)
    (hB : 0<B) (hStart : ∀ c∈roots,c.history.back.head?=c.parent) :
    (∀ c o,Action.read c o∈xs → c.history.back.head?=c.parent) ∧
      (∀ c o,Action.invoke c o∈xs → c.history.back.head?=c.parent) := by
  let P := actualPresentation Root g os B hinit
  have h : Causal P.next (roots,∅) xs := hc
  apply h.good_callers (G:=fun c=>c.history.back.head?=c.parent)
  · exact ⟨hStart,by simp⟩
  · intro c o _ _
    change ((o.2::o.1.history.back).take B).head?=some o.2
    rw [List.head?_take,ite_eq_right hB.ne',List.head?_cons]

theorem logicalPrivateReroot_parent_test
    (ban : Finset Offer) (e : HostEdge g)
    (c : Call Root g os B) (hC : c.history.back.head?=c.parent)
    (u : OfferType os) (hu : u.val∉ban) :
    (logicalPrivateReroot ban e c).parent=some (trimmedPresentType ban u hu) ↔ c.parent=some u := by
  classical
  change (ordinaryPrivateTail ban c.history.back).head?=some (trimmedPresentType ban u hu) ↔ _
  cases hWord : c.history.back with
  | nil =>
    rw [hWord,List.head?_nil] at hC
    simp [ordinaryPrivateTail,hC.symm]
  | cons a as =>
    rw [hWord,List.head?_cons] at hC
    by_cases hA : a.val∈ban
    · have hn : a≠u := fun he=>hu (he ▸ hA)
      simp [ordinaryPrivateTail,hA,hC.symm,hn]
    · simp only [ordinaryPrivateTail,dite_eq_right hA,List.head?_cons,hC.symm,Option.some.injEq]
      constructor
      · intro he
        exact Subtype.ext (congrArg (fun z : OfferType (trimOffers os ban)=>z.val) he)
      · rintro rfl
        rfl

theorem actual_ordinary_candidate_intersection_at_private_start
    (hinit : ∀ T∈os,Eligible g T)
    (ban : Finset Offer) (e : HostEdge g) (o : Address Root g os B)
    {seed : Finset Edge} {seen : Finset ℕ} (hAll : within seen g.toFinset=seed)
    (hOutside : ¬faceEdges o.2.val⊆seed) (hFocus : (physicalCall o.1).focus⊆seed)
    (hStart : ordinaryPrivateTail ban o.1.history.back=[])
    (hE : e.val∈(physicalCall o.1).focus) (hT : e.val∈faceEdges o.2.val) :
    ∀ f : HostEdge g,f.val∈o.2.val.edges →
      (f.val∈(physicalCall o.1).focus ↔ f.val∈physicalFocus (logicalPrivateReroot ban e o.1).focus) := by
  have hHost : faceEdges o.2.val⊆g.toFinset :=
    fun a ha=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit _ (List.mem_toFinset.mp o.2.property))) a (mem_faceEdges.mp ha))
  intro f hf
  rw [logicalPrivateReroot_focus_at_start ban e _ hStart]
  simp only [physicalFocus,Finset.map_singleton,Finset.mem_singleton,Function.Embedding.coeFn_mk]
  exact ⟨fun hx=>outside_face_has_unique_planted_resource hAll hHost hOutside (hFocus hx) (hFocus hE)
    (mem_faceEdges.mpr hf) hT,fun h=>h.symm ▸ hE⟩

theorem logicalPrivateAddress_catalog_iff
    (ban : Finset Offer) (e : HostEdge g) (o : Address Root g os B) (ho : o.2.val∉ban)
    (hC : o.1.history.back.head?=o.1.parent)
    (hFront : ∀ f : HostEdge g,f.val∈o.2.val.edges →
      (f.val∈(physicalCall o.1).focus ↔ f.val∈physicalFocus (logicalPrivateReroot ban e o.1).focus)) :
    logicalPrivateAddress ban e o ho∈catalog (logicalPrivateReroot ban e o.1) ↔ o∈catalog o.1 := by
  simp only [catalog_mem,logicalPrivateAddress,true_and,candidate]
  change (some o.2.val≠(logicalPrivateReroot ban e o.1).parent.map Subtype.val ∧
      ∃ a∈physicalFocus (logicalPrivateReroot ban e o.1).focus,a∈o.2.val.edges) ↔ _
  have hP : some o.2.val=(logicalPrivateReroot ban e o.1).parent.map Subtype.val ↔
      some o.2.val=o.1.parent.map Subtype.val := by
    have helper {ls : List Offer} (p : Option (OfferType ls)) (a : OfferType ls) :
        some a.val=p.map Subtype.val ↔ p=some a := by
      cases p with
      | none => simp
      | some b =>
        change (some a.val : Option Offer)=some b.val ↔ some b=some a
        exact ⟨fun h=>congrArg some (Subtype.ext (Option.some.inj h).symm),
          fun h=>congrArg (fun z : OfferType ls=>some z.val) (Option.some.inj h).symm⟩
    change some (trimmedPresentType ban o.2 ho).val=(logicalPrivateReroot ban e o.1).parent.map Subtype.val ↔
      some o.2.val=o.1.parent.map Subtype.val
    rw [helper _ (trimmedPresentType ban o.2 ho),helper _ o.2]
    exact logicalPrivateReroot_parent_test ban e o.1 hC o.2 ho
  refine and_congr (not_congr hP) ?_
  constructor
  · rintro ⟨a,ha,hAT⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨f.val,(hFront _ hAT).mpr ha,hAT⟩
  · rintro ⟨a,ha,hAT⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨f.val,(hFront _ hAT).mp ha,hAT⟩

end
end JSP960.TrueFourCycle


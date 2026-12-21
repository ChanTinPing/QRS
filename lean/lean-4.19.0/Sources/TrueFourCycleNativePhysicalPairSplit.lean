module

public import TrueFourCycleNativeRootTrimWords
@[expose] public section

/-! A full paired native query at a triangle's two child resources is
literally the conjunction of two singleton checks **on the same
physical clock bank**. The parent triangle is omitted. Independence
is not asserted by this deterministic comparison. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem cone_two_edges_force_one_type {a b : Offer} {e f : Edge} (hne : e≠f)
    (he₁ : e∈faceEdges a) (hf₁ : f∈faceEdges a) (he₂ : e∈faceEdges b) (hf₂ : f∈faceEdges b) :
    a=b := by
  have he := face_edge_endpoints he₂
  have hf := face_edge_endpoints hf₂
  apply offer_eq_of_verts_eq
  exact Finset.eq_of_subset_of_card_le (two_focus_resources_enroll_face he₁ hf₁ hne he.1 he.2 hf.1 hf.2)
    (by rw [faceVerts_card,faceVerts_card])

private def samePhysicalCall {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (a : Call Root₁ g os B₁) (b : Call Root₂ g os B₂) : Prop :=
  physicalCall a = physicalCall b

private theorem focusCall_ext_local (a b : FocusCall)
    (hf : a.focus=b.focus) (hp : a.parent=b.parent) : a=b := by
  cases a
  cases b
  simp_all

theorem equal_physical_call_reads_and_bit
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (a : Call Root₁ g os B₁) (b : Call Root₂ g os B₂)
    (h : physicalCall a=physicalCall b) (k : ℕ) (t : ℝ) :
    (((reads (timed (fun o=>p o.2) catalog nextCall k a t).1).map Prod.snd).Perm
       ((reads (timed (fun o=>p o.2) catalog nextCall k b t).1).map Prod.snd)) ∧
      (timed (fun o=>p o.2) catalog nextCall k a t).2=(timed (fun o=>p o.2) catalog nextCall k b t).2 := by
  let P := actualPresentation Root₁ g os B₁ hinit
  let Q := actualPresentation Root₂ g os B₂ hinit
  refine timed_physical_relabel p hp Prod.snd Prod.snd catalog catalog nextCall nextCall
    samePhysicalCall ?_ ?_ k a b h t
  · intro c d he
    change physicalCall c=physicalCall d at he
    simp only [catalog,List.map_map,Function.comp_def]
    rw [he]
  · intro c d he o ho v hv hKind
    change physicalCall c=physicalCall d at he
    change physicalCall (nextCall o)=physicalCall (nextCall v)
    have hf := congrArg FocusCall.focus he
    have hType := congrArg Subtype.val hKind
    change (P.data (P.next o))=(Q.data (Q.next v))
    apply focusCall_ext_local
    · rw [P.childFocus c o ho,Q.childFocus d v hv]
      change (o.2.val).edges.toFinset \ (physicalCall c).focus =
        (v.2.val).edges.toFinset \ (physicalCall d).focus
      rw [hf,hType]
    · rw [P.childParent c o ho,Q.childParent d v hv]
      exact congrArg some hType

private theorem paired_root_bit_iff_children
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (p : OfferType os→ℝ) (k : ℕ) (t : ℝ) (c : Call Root g os B) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true ↔
      ∀ o∈catalog c,p o.2<t → (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).2=false := by
  rw [show (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2 =
      ((scanner (catalog∘nextCall) (k+1) t (catalog c)).run (fun a=>p a.2)).2 from
      congrArg Prod.snd (timed_reads (fun a : Address Root g os B=>p a.2) catalog nextCall (k+1) c t),scanner_succ_survives_iff]
  apply forall_congr'
  intro o
  rw [show (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).2 =
      ((scanner (catalog∘nextCall) k (p o.2) ((catalog∘nextCall) o)).run (fun a=>p a.2)).2 from
      congrArg Prod.snd (timed_reads (fun a : Address Root g os B=>p a.2) catalog nextCall k (nextCall o) (p o.2))]

set_option maxHeartbeats 1400000 in
theorem paired_physical_survival_iff_singletons
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (pair left right : Call Root g os B) (e f : Edge) (T : Offer)
    (hEF : e≠f) (hE : e∈faceEdges T) (hF : f∈faceEdges T)
    (hpair : (physicalCall pair).focus={e,f}) (hleft : (physicalCall left).focus={e})
    (hright : (physicalCall right).focus={f})
    (hp₀ : (physicalCall pair).parent=some T)
    (hp₁ : (physicalCall left).parent=some T) (hp₂ : (physicalCall right).parent=some T)
    (k : ℕ) (t : ℝ) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) pair t).2=true ↔
      (timed (fun a=>p a.2) catalog nextCall (k+1) left t).2=true ∧
      (timed (fun a=>p a.2) catalog nextCall (k+1) right t).2=true := by
  let P := actualPresentation Root g os B hinit
  have can (U : Offer) (hU : some U≠some T) (hS : e∈faceEdges U) (hR : f∈faceEdges U) : False :=
    hU (congrArg some (cone_two_edges_force_one_type hEF hS hR hE hF))
  have hMember (o : OfferType os) :
      (pair,o)∈catalog pair ↔ (left,o)∈catalog left ∨ (right,o)∈catalog right := by
    simp only [catalog_mem,true_and,candidate,hpair,hleft,hright,hp₀,hp₁,hp₂]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hN,u,hu,huT⟩
      rcases hu with rfl|rfl
      · exact Or.inl ⟨hN,_,rfl,huT⟩
      · exact Or.inr ⟨hN,_,rfl,huT⟩
    · rintro (⟨hN,u,rfl,huT⟩|⟨hN,u,rfl,huT⟩)
      · exact ⟨hN,_,Or.inl rfl,huT⟩
      · exact ⟨hN,_,Or.inr rfl,huT⟩
  have hChild (o : OfferType os) (s : Bool) (r : Call Root g os B)
      (hs : (r,o)∈catalog r) (ha : (pair,o)∈catalog pair)
      (he : (physicalCall r).focus={if s then e else f})
      (hN : (physicalCall r).parent=some T) :
      (timed (fun a=>p a.2) catalog nextCall k (nextCall (pair,o)) (p o)).2 =
        (timed (fun a=>p a.2) catalog nextCall k (nextCall (r,o)) (p o)).2 := by
    have hParent : some o.val≠some T := (catalog_mem.mp hs).2.1.trans_eq hN
    obtain ⟨u,hu,huT⟩ := (catalog_mem.mp hs).2.2
    have hU := (Finset.mem_singleton.mp (he ▸ hu))
    have hoSide : (if s then e else f)∈faceEdges o.val := hU ▸ mem_faceEdges.mpr huT
    have hEq : physicalCall (nextCall (pair,o)) = physicalCall (nextCall (r,o)) := by
      change P.data (P.next (pair,o))=P.data (P.next (r,o))
      apply focusCall_ext_local
      · rw [P.childFocus pair (pair,o) ha,P.childFocus r (r,o) hs]
        change faceEdges o.val \ (physicalCall pair).focus = faceEdges o.val \ (physicalCall r).focus
        rw [hpair,he]
        cases s
        · have he' : e∉faceEdges o.val := fun he' => can o.val hParent he' hoSide
          ext x
          by_cases hx : x=e
          · subst x; simp [he']
          · simp [hx]
        · have hf' : f∉faceEdges o.val := fun hf' => can o.val hParent hoSide hf'
          ext x
          by_cases hx : x=f
          · subst x; simp [hf']
          · simp [hx]
      · rw [P.childParent pair (pair,o) ha,P.childParent r (r,o) hs]
        rfl
    exact (equal_physical_call_reads_and_bit hinit p hp _ _ hEq k (p o)).2
  simp only [paired_root_bit_iff_children]
  constructor
  · intro h
    constructor
    · intro o ho ht
      have hc := (catalog_mem.mp ho).1
      rcases o with ⟨a,u⟩
      change a=left at hc
      subst a
      have hp' := (hMember u).mpr (Or.inl ho)
      exact (hChild u true left ho hp' hleft hp₁).symm.trans (h _ hp' ht)
    · intro o ho ht
      have hc := (catalog_mem.mp ho).1
      rcases o with ⟨a,u⟩
      change a=right at hc
      subst a
      have hp' := (hMember u).mpr (Or.inr ho)
      exact (hChild u false right ho hp' hright hp₂).symm.trans (h _ hp' ht)
  · rintro ⟨hl,hr⟩ o ho ht
    have hc := (catalog_mem.mp ho).1
    rcases o with ⟨a,u⟩
    change a=pair at hc
    subst a
    rcases (hMember u).mp ho with hL|hR
    · exact (hChild u true left hL ho hleft hp₁).trans (hl _ hL ht)
    · exact (hChild u false right hR ho hright hp₂).trans (hr _ hR ht)

end
end JSP960.TrueFourCycle


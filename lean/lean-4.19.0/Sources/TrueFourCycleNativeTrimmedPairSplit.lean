module

public import TrueFourCycleNativePhysicalPairSplit
@[expose] public section

/-! After trimming the named parent triangle, a physical pair again
splits into singleton survival checks, now with the parent absent.
The full statement is deterministic on one clock bank; independence
will come from checked coordinate disjointness, not from trimming. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem focusCall_ext_gone (a b : FocusCall)
    (hf : a.focus=b.focus) (hp : a.parent=b.parent) : a=b := by
  cases a
  cases b
  simp_all

private theorem trimmed_paired_root_bit_iff_children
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
theorem trimmed_paired_physical_survival_iff_singletons
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (pair left right : Call Root g os B) (e f : Edge) (T : Offer)
    (hEF : e≠f) (hE : e∈faceEdges T) (hF : f∈faceEdges T) (hGone : T∉os)
    (hpair : (physicalCall pair).focus={e,f}) (hleft : (physicalCall left).focus={e})
    (hright : (physicalCall right).focus={f})
    (hp₁ : (physicalCall left).parent=(physicalCall pair).parent)
    (hp₂ : (physicalCall right).parent=(physicalCall pair).parent)
    (k : ℕ) (t : ℝ) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) pair t).2=true ↔
      (timed (fun a=>p a.2) catalog nextCall (k+1) left t).2=true ∧
      (timed (fun a=>p a.2) catalog nextCall (k+1) right t).2=true := by
  let P := actualPresentation Root g os B hinit
  have can (U : OfferType os) (hS : e∈faceEdges U.val) (hR : f∈faceEdges U.val) : False :=
    hGone ((cone_two_edges_force_one_type hEF hS hR hE hF) ▸ List.mem_toFinset.mp U.property)
  have hMember (o : OfferType os) :
      (pair,o)∈catalog pair ↔ (left,o)∈catalog left ∨ (right,o)∈catalog right := by
    simp only [catalog_mem,true_and,candidate,hpair,hleft,hright,hp₁,hp₂]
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
      (he : (physicalCall r).focus={if s then e else f}) :
      (timed (fun a=>p a.2) catalog nextCall k (nextCall (pair,o)) (p o)).2 =
        (timed (fun a=>p a.2) catalog nextCall k (nextCall (r,o)) (p o)).2 := by
    obtain ⟨u,hu,huT⟩ := (catalog_mem.mp hs).2.2
    have hU := (Finset.mem_singleton.mp (he ▸ hu))
    have hoSide : (if s then e else f)∈faceEdges o.val := hU ▸ mem_faceEdges.mpr huT
    have hEq : physicalCall (nextCall (pair,o)) = physicalCall (nextCall (r,o)) := by
      change P.data (P.next (pair,o))=P.data (P.next (r,o))
      apply focusCall_ext_gone
      · rw [P.childFocus pair (pair,o) ha,P.childFocus r (r,o) hs]
        change faceEdges o.val \ (physicalCall pair).focus = faceEdges o.val \ (physicalCall r).focus
        rw [hpair,he]
        cases s
        · have he' : e∉faceEdges o.val := fun he' => can o he' hoSide
          ext x
          by_cases hx : x=e
          · subst x; simp [he']
          · simp [hx]
        · have hf' : f∉faceEdges o.val := fun hf' => can o hoSide hf'
          ext x
          by_cases hx : x=f
          · subst x; simp [hf']
          · simp [hx]
      · rw [P.childParent pair (pair,o) ha,P.childParent r (r,o) hs]
        rfl
    exact (equal_physical_call_reads_and_bit hinit p hp _ _ hEq k (p o)).2
  simp only [trimmed_paired_root_bit_iff_children]
  constructor
  · intro h
    constructor
    · intro o ho ht
      have hc := (catalog_mem.mp ho).1
      rcases o with ⟨a,u⟩
      change a=left at hc
      subst a
      have hp' := (hMember u).mpr (Or.inl ho)
      exact (hChild u true left ho hp' hleft).symm.trans (h _ hp' ht)
    · intro o ho ht
      have hc := (catalog_mem.mp ho).1
      rcases o with ⟨a,u⟩
      change a=right at hc
      subst a
      have hp' := (hMember u).mpr (Or.inr ho)
      exact (hChild u false right ho hp' hright).symm.trans (h _ hp' ht)
  · rintro ⟨hl,hr⟩ o ho ht
    have hc := (catalog_mem.mp ho).1
    rcases o with ⟨a,u⟩
    change a=pair at hc
    subst a
    rcases (hMember u).mp ho with hL|hR
    · exact (hChild u true left hL ho hleft).trans (hl _ hL ht)
    · exact (hChild u false right hR ho hright).trans (hr _ hR ht)

end
end JSP960.TrueFourCycle



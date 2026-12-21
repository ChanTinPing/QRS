module

public import TrueFourCycleNativePrivateEffectiveContinuation
@[expose] public section

/-! Add a host-resource label without adding any actual candidate.
The original call, catalogue, child focus and scanner bit are preserved.
A query of the dummy resource has no reads because its catalogue is empty. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

variable {Root : Type*} {g g' : Graph} {os : List Offer} {B : ℕ}

def closureHostEdge (h : g.toFinset ⊆ g'.toFinset) : HostEdge g ↪ HostEdge g' :=
  ⟨fun e=>⟨e.val,h e.property⟩,fun _ _ he=>
    Subtype.ext (congrArg (fun e : HostEdge g' => e.val) he)⟩

def closureCall (h : g.toFinset ⊆ g'.toFinset) (c : Call Root g os B) :
    Call Root g' os B :=
  ⟨c.root,c.history,c.focus.map (closureHostEdge h),c.parent⟩

def closureAddress (h : g.toFinset ⊆ g'.toFinset) (o : Address Root g os B) :
    Address Root g' os B :=
  (closureCall h o.1,o.2)

@[simp] theorem closure_physical_focus (h : g.toFinset ⊆ g'.toFinset)
    (f : Finset (HostEdge g)) :
    physicalFocus (f.map (closureHostEdge h)) = physicalFocus f := by
  unfold physicalFocus
  rw [Finset.map_map]
  rfl

@[simp] theorem closure_physical_call (h : g.toFinset ⊆ g'.toFinset)
    (c : Call Root g os B) : physicalCall (closureCall h c)=physicalCall c := by
  simp [physicalCall,closureCall]

theorem closure_catalog (h : g.toFinset ⊆ g'.toFinset) (c : Call Root g os B) :
    catalog (closureCall h c)=(catalog c).map (closureAddress h) := by
  classical
  simp [catalog,List.map_map,Function.comp_def,closureAddress]

theorem closure_child (h : g.toFinset ⊆ g'.toFinset)
    (hReal : ∀ T : OfferType os,∀ e∈T.val.edges,e∈g.toFinset)
    (o : Address Root g os B) :
    nextCall (closureAddress h o)=closureCall h (nextCall o) := by
  classical
  rcases o with ⟨c,T⟩
  simp only [nextCall,closureAddress,closureCall,Call.mk.injEq,true_and,and_true,
    closure_physical_focus]
  ext e
  simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hF,hNot⟩
    exact ⟨⟨e.val,hReal T e.val hF⟩,⟨hF,hNot⟩,Subtype.ext rfl⟩
  · rintro ⟨u,⟨hF,hNot⟩,rfl⟩
    exact ⟨hF,hNot⟩

theorem closure_preserves_timed_bit (h : g.toFinset ⊆ g'.toFinset)
    (hReal : ∀ T : OfferType os,∀ e∈T.val.edges,e∈g.toFinset)
    (get : Address Root g os B→ℝ) (get' : Address Root g' os B→ℝ)
    (hGet : ∀ o,get' (closureAddress h o)=get o)
    (k : ℕ) (c : Call Root g os B) (t : ℝ) :
    (timed get' catalog nextCall k (closureCall h c) t).2 =
      (timed get catalog nextCall k c t).2 := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [timed_succ_bit_iff_all_earlier_reject,closure_catalog]
    constructor
    · intro hBit o ho ht
      have hRec := hBit (closureAddress h o) (List.mem_map.mpr ⟨o,ho,rfl⟩)
        (by simpa only [hGet] using ht)
      simpa only [closure_child h hReal,hGet,ih] using hRec
    · intro hBit o ho ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      have hRec := hBit a ha (by simpa only [hGet] using ht)
      simpa only [closure_child h hReal,hGet,ih] using hRec

theorem dummy_closure_catalog_empty (d : HostEdge g) (tag : Root)
    (hNo : ∀ T : OfferType os,d.val∉T.val.edges) :
    catalog (rootCall (os:=os) (L:=B) tag {d})=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o ho
  obtain ⟨_,he,hF,hT⟩ := (catalog_mem.mp ho).2
  have hh : he=d.val := by simpa [rootCall,physicalCall,physicalFocus] using hF
  exact hNo o.2 (hh ▸ hT)

theorem dummy_closure_timed_bit (d : HostEdge g) (tag : Root)
    (hNo : ∀ T : OfferType os,d.val∉T.val.edges)
    (get : Address Root g os B→ℝ) (k : ℕ) (t : ℝ) :
    (timed get catalog nextCall k (rootCall (os:=os) (L:=B) tag {d}) t).2=true := by
  cases k with
  | zero => rfl
  | succ k =>
    exact (timed_succ_bit_iff_all_earlier_reject get catalog nextCall k _ t).mpr
      (by simp [dummy_closure_catalog_empty d tag hNo])

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeEffectiveMarkedAncestry
@[expose] public section

/-! A real selector-mismatch record paired with a nonzero effective
signed mark forces a *new physical defect* on a jointly enrolled
support of bounded size. The second route is extracted from the
marked effective scan, not assumed to have run on the true tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem CatalogReadAncestry.actual_invoked_depth
    (hinit : ∀ T∈os,Eligible g T)
    {r d : Call Root g os B} {p : Address Root g os B}
    {mark : List (Action (Call Root g os B) (Address Root g os B))}
    (hPath : CatalogReadAncestry (actualPresentation Root g os B hinit) r d p mark)
    (hCap : mark.length/2+r.history.back.length≤B) :
    ∀ c o,Action.invoke c o∈mark → c.history.back.length<B := by
  induction hPath with
  | atRoot h =>
    intro c o ho
    simp only [List.mem_singleton] at ho
    cases ho
  | @child r a d p ys hCat hTail ih =>
    intro c o ho
    rcases List.mem_cons.mp ho with hh|ho
    · cases hh
    · rcases List.mem_cons.mp ho with hh|ho
      · obtain ⟨rfl,_⟩ := Action.invoke.inj hh
        simp only [List.length_cons] at hCap
        omega
      · have hRoot := (catalog_mem.mp hCat).1
        have hNext : (nextCall a).history.back.length≤r.history.back.length+1 := by
          change ((a.2::a.1.history.back).take B).length≤_
          rw [hRoot,List.length_take,List.length_cons]
          exact Nat.min_le_right _ _
        simp only [List.length_cons] at hCap
        have hC : ys.length/2+(nextCall a).history.back.length≤B := by omega
        exact ih hC c o ho

set_option maxHeartbeats 3100000 in
theorem actual_selector_disagreement_and_active_effective_flip_pay_joint_extra
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {old localOld : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (hOld : Chronology (actualPresentation Root g os B hinit) seen old)
    (hCa : Causal nextCall (roots,∅) old) (hSubset : localOld⊆old)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (r₁ r₂ : Call Root g os B) (h₁ : (physicalCall r₁).focus⊆seed) (h₂ : r₂∈roots)
    (hw₁ : r₁.history.back=[] ∧ r₁.parent=none)
    (hw₂ : r₂.history.back=[] ∧ r₂.parent=none)
    (hLocal : Causal nextCall ({r₁},∅) localOld)
    (hB : 0<B)
    (hDepth : ∀ c o,Action.invoke c o∈localOld → c.history.back.length<B)
    {c : Call Root g os B} {o : Address Root g os B}
    (ho : Action.read c o∈localOld)
    (target : EffectiveScopedBase g os B ban) (fuel : ℕ) (hCap : fuel+r₂.history.back.length≤B)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (hAgree : ∀ a,a≠target→l a=r a)
    (t : ℝ)
    (hFlip : (timed (l∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel r₂ t).2≠
      (timed (r∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel r₂ t).2)
    (hRaw : o.2=rawMarkerOf ban target)
    (hDistinct : logicalMarkerOf seed ban o≠target) :
    ∃ d p mark, CatalogReadAncestry (actualPresentation Root g os B hinit) r₂ d p mark ∧
      logicalMarkerOf seed ban p=target ∧ mark.length≤2*fuel+1 ∧
      0<(extraSnapshot (actualPresentation Root g os B hinit) seed seen (old++mark)).card := by
  obtain ⟨d,p,mark,hTarget,hSame,hLength,hPath⟩ :=
    effective_scoped_signed_flip_has_valid_marker hinit seed ban target fuel l r hAgree t r₂ hFlip
  have hNewDepth := hPath.actual_invoked_depth hinit (by omega : mark.length/2+r₂.history.back.length≤B)
  have hI := selector_mismatch_with_declared_active_mark_forces_joint_extra hinit hOld hCa hSubset
    hCanon hAll hRoots ban hBan r₁ r₂ h₁ h₂ hw₁ hw₂ hLocal hB hDepth hNewDepth ho hPath
    (hRaw.trans hSame.symm) (fun h=>hDistinct (h.trans hTarget))
  exact ⟨d,p,mark,hPath,hTarget,hLength,Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)⟩

end
end JSP960.TrueFourCycle


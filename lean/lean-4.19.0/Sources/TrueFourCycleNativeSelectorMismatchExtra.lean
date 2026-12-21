module

public import TrueFourCycleNativePredictableCoordInjective
@[expose] public section

/-! The active marked occurrence need not have been queried before
the selector mismatch. Its *declared active ancestry* can be
appended as a physical support certificate without conditioning
on any of its clocks. If an earlier read of the same raw type has
a different logical base address, the joint registered support
cannot have zero additional extras. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

inductive CatalogReadAncestry (P : Presentation O C g os) :
    C → C → O → List (Action C O) → Prop
  | atRoot {r q} : q∈P.catalog r → CatalogReadAncestry P r r q [.read r q]
  | child {r q c o ys} : q∈P.catalog r →
      CatalogReadAncestry P (P.next q) c o ys →
      CatalogReadAncestry P r c o (.read r q::.invoke r q::ys)

theorem CatalogReadAncestry.terminal_mem
    {P : Presentation O C g os} {r c : C} {o : O} {ys : List (Action C O)}
    (p : CatalogReadAncestry P r c o ys) : Action.read c o∈ys := by
  induction p with
  | atRoot => exact List.mem_cons_self
  | child _ _ ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

theorem CatalogReadAncestry.gives_chronology
    {P : Presentation O C g os} {r c : C} {o : O} {ys : List (Action C O)}
    (p : CatalogReadAncestry P r c o ys) (seen : Finset ℕ)
    (hR : coversFocus seen (P.data r).focus) :
    Chronology P seen ys := by
  induction p generalizing seen with
  | atRoot h => exact .next (Or.inl rfl) h hR (.nil _)
  | @child r q c o ys h hTail ih =>
    refine .next (Or.inl rfl) h hR (.next (Or.inr rfl) h hR ?_)
    apply ih
    apply PivotVisit.covers_child
    · have hC := hR _ (visit_spec P h).2
      intro b
      cases b
      · exact hC.1
      · exact hC.2
    · rw [P.childFocus _ _ h,(visit_spec P h).1]
      exact Finset.sdiff_subset

theorem CatalogReadAncestry.gives_causal
    {P : Presentation O C g os} {r c : C} {o : O} {ys : List (Action C O)}
    (p : CatalogReadAncestry P r c o ys) (s : Ready C O) (hR : r∈s.1) :
    Causal P.next s ys := by
  induction p generalizing s with
  | atRoot _ => exact .cons hR (.nil _)
  | child _ _ ih =>
    refine .cons hR (.cons (by simp [qualifies,remember]) ?_)
    exact ih _ (by simp [remember])

set_option maxHeartbeats 2900000 in
theorem selector_mismatch_with_declared_active_mark_forces_joint_extra
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {old mark l : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (hOld : Chronology (actualPresentation Root g os B hinit) seen old)
    (hCa : Causal nextCall (roots,∅) old) (hl : l⊆old)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (r₁ r₂ : Call Root g os B) (h₁ : (physicalCall r₁).focus⊆seed) (h₂ : r₂∈roots)
    (hw₁ : r₁.history.back=[] ∧ r₁.parent=none)
    (hw₂ : r₂.history.back=[] ∧ r₂.parent=none)
    (hLocal₁ : Causal nextCall ({r₁},∅) l)
    (hB : 0<B)
    (hDepth₁ : ∀ c o,Action.invoke c o∈l → c.history.back.length<B)
    (hDepth₂ : ∀ c o,Action.invoke c o∈mark → c.history.back.length<B)
    {c d : Call Root g os B} {o p : Address Root g os B}
    (ho : Action.read c o∈l)
    (hp : CatalogReadAncestry (actualPresentation Root g os B hinit) r₂ d p mark)
    (hSame : o.2=p.2)
    (hDifferent : (predictableScopedReplayClock seed ban o ()).1≠
      (predictableScopedReplayClock seed ban p ()).1) :
    extraSnapshot (actualPresentation Root g os B hinit) seed seen (old++mark)≠∅ := by
  classical
  intro hClean
  let P := actualPresentation Root g os B hinit
  have hS : coversFocus seen (P.data r₂).focus := by
    intro e he
    have hM : e∈within seen g.toFinset := hAll.symm ▸ hRoots r₂ h₂ he
    exact (Finset.mem_filter.mp hM).2
  have hCh := hOld.append P (hp.gives_chronology _ (hS.mono (advance_extends P _ _)))
  have hMem := (memory_extends P.next (roots,∅) old).1 h₂
  have hC : Causal P.next (roots,∅) (old++mark) := hCa.append (hp.gives_causal _ hMem)
  have hLocal₂ : Causal P.next ({r₂},∅) mark := hp.gives_causal _ rfl
  have hEq := (actual_old_equal_raw_keys_have_equal_predictable_keys hinit hCh hC
    (fun a ha=>List.mem_append_left _ (hl ha)) (fun a ha=>List.mem_append_right _ ha)
    hCanon hAll hRoots ban hBan hClean r₁ r₂ h₁ (hRoots r₂ h₂) hw₁ hw₂ hLocal₁ hLocal₂ hB
    hDepth₁ hDepth₂ ho hp.terminal_mem () ()).mpr (congrArg (fun a=>(a,())) hSame)
  exact hDifferent (congrArg Prod.fst hEq)

end
end JSP960.TrueFourCycle


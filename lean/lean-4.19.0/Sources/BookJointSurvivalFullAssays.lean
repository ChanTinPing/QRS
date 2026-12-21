module

public import BookJointSurvivalDecodedCuts
public import BookJointSurvivalCommonFuel
public import BookJointSurvivalBanPrune
@[expose] public section

/-! The actual completed book supplies every untouched root, and every
selected native pair has the same deterministic raw-depth cap, including
when its witness comes from the stopped chronological prefix. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation
open scoped List

theorem timedBook_success_contains_full_root {C O V : Type*} [LinearOrder V]
    (get : O → V) (catalog : C → List O) (next : O → C)
    (D : ℕ) (t : V) (cs : List C) (root : C)
    (hPass : (timedBook get catalog next D t cs).2 = true) (hRoot : root ∈ cs) :
    (timed get catalog next D root t).2 = true ∧
    ∃ before after,
      (timedBook get catalog next D t cs).1 = before ++ ((timed get catalog next D root t).1 ++ after) := by
  induction cs with
  | nil => simp at hRoot
  | cons c cs ih =>
    cases hh : (timed get catalog next D c t).2
    · simp [timedBook,hh] at hPass
    · have hPass' : (timedBook get catalog next D t cs).2 = true := by
        simpa [timedBook,hh] using hPass
      rcases List.mem_cons.mp hRoot with he | hm
      · subst root
        exact ⟨hh,[],(timedBook get catalog next D t cs).1,by simp [timedBook,hh]⟩
      · obtain ⟨hp,u,v,hEq⟩ := ih hPass' hm
        exact ⟨hp,(timed get catalog next D c t).1++u,v,by simp [timedBook,hh,hEq,List.append_assoc]⟩

theorem timedBook_stopped_common_fuel_preceding {O C V : Type*} [LinearOrder V]
    (get : O → V) (catalog : C → List O) (next : O → C)
    (D : ℕ) (t : V) (cs : List C)
    (hNo : ∀ c ∈ cs, ¬ RawReach get catalog next D c t)
    (hN : (timedBook get catalog next D t cs).1.Nodup)
    {xs : List (Action C O)} (hPrefix : xs <+: (timedBook get catalog next D t cs).1)
    {d : C} {o : O} (ho : Action.invoke d o ∈ xs) :
    ∃ early gap late, (timed get catalog next D d (get o)).2 = true ∧
      xs = early ++ ((timed get catalog next D d (get o)).1 ++ (gap ++ Action.invoke d o :: late)) := by
  obtain ⟨u,v,w,hPass,he⟩ :=
    timedBook_common_fuel_preceding_block get catalog next D t cs hNo (hPrefix.subset ho)
  rw [he] at hN hPrefix
  obtain ⟨z,hz⟩ := prefix_through_unique_event hN hPrefix ho
  exact ⟨u,v,z,hPass,by simpa [List.append_assoc] using hz.symm⟩

section Canonical
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

noncomputable def actualBirthType (hinit : ∀ T ∈ os, Eligible g T)
    (seen : Finset ℕ) (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (i : Fin (firstIntroductions seen (timelineVisits (actualPresentation Root g os B hinit) xs)).length) :
    Offer :=
  ((firstIntroductions seen (timelineVisits (actualPresentation Root g os B hinit) xs)).get i).face

theorem canonical_actual_birth_verts (hinit : ∀ T ∈ os, Eligible g T)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action (Call Root g os B) (Address Root g os B))}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    ∀ i, faceVerts (actualBirthType hinit seen xs i) =
      (h.birthLog _ hHost hCanon hSeed).birthVertices i := by
  intro i
  exact PivotVisit.verts _

set_option maxHeartbeats 900000 in
theorem canonical_untouched_evidence
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (D : ℕ) (t : ℝ)
    (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hPass : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).2 = true)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let xs := (timedBook get catalog nextCall D t cs).1
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := timedBook_safe P₀ get D t cs seen hRoots
    let V := H.birthLog P₀ hHost hCanon hSeed
    ∀ (r : Call Root g os B) (e : Edge), r ∈ cs → (physicalCall r).focus = {e} →
      e ∉ V.asResourceForest.retain (V.repairMarks offers) →
      (timed get catalog nextCall D r t).2 = true ∧
      (∀ c o, Action.invoke c o ∈ (timed get catalog nextCall D r t).1 →
        P₀.kind o ∉ V.retainedBirthTypes (V.repairMarks offers) (actualBirthType hinit seen xs)) ∧
      ∃ ev : AssayEvidence P₀ V offers (V.repairMarks offers) xs,
        ev.block.Sublist xs ∧ ev.root = r ∧ ev.block = (timed get catalog nextCall D r t).1 ∧ ev.port.focus = {e} := by
  intro P₀ get xs hHost H V r e hr hF hOff
  obtain ⟨hp,u,v,hEq⟩ := timedBook_success_contains_full_root get catalog nextCall D t cs r hPass hr
  have he : e ∈ seed := hRootSeed r hr (hF.symm ▸ Finset.mem_singleton_self e)
  have hc := timedBook_causal get catalog nextCall D t cs ({c | c ∈ cs},∅) (fun _ h => h)
  have hC := H.block_context P₀ hHost hc hEq hCanon hSeed hEnabled hRootSeed offers hO
  let ev := AssayEvidence.untouched_seed P₀ V offers hF he hOff get D t hC
    (canonical_catalog_type_injective hinit)
  have hFwd := retained_assay_forward P₀ V offers (V.asResourceForest.retain (V.repairMarks offers))
    (BirthLog.marks_in_retained_core V offers) (V.asResourceForest.retain_closed _)
    hC.2.1 (timed_causal _ _ _ _ _ _ ({r},∅) rfl)
    (untouched_seed_native P₀ V offers hF he hOff) hC.2.2.1 hC.2.2.2.1
    (by
      intro o ho i _ hPivot b hRb
      change edge (V.parent i false) (V.parent i true) ∈ (physicalCall r).focus at hPivot
      rw [hF] at hPivot
      have hEq := Finset.mem_singleton.mp hPivot
      exact hOff (hEq ▸ V.asResourceForest.retain_closed _ _ hRb _
        (V.resourceParent_birth i b)))
  refine ⟨hp,repair_assay_does_not_invoke_retained_types P₀ V (V.repairMarks offers) _
    (canonical_actual_birth_verts hinit hHost H hCanon hSeed) hFwd.2.2,ev,?_ ,rfl,rfl,rfl⟩
  change (timed get catalog nextCall D r t).1 <+ xs
  change xs = u ++ ((timed get catalog nextCall D r t).1 ++ v) at hEq
  rw [hEq]
  exact ((List.prefix_append _ _).sublist).trans ((List.suffix_append _ _).sublist)

theorem canonical_native_common_evidence
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (D : ℕ) (t : ℝ)
    (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hNo : ∀ c ∈ cs, ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c t)
    {xs zs : List (Action (Call Root g os B) (Address Root g os B))}
    (hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := ((hPref ▸ timedBook_safe P₀ get D t cs seen hRoots : Chronology P₀ seen (xs++zs)).prefix P₀)
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers
    let F := V.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P₀ xs)).length) (b d : Bool),
      F.step (V.bornEdge j d) (V.bornEdge i b) → j ∉ V.retainedTwins M →
      ∃ (A : Offer) (root : Call Root g os B),
        A = actualBirthType hinit seen xs i ∧
        (physicalCall root).parent = some (actualBirthType hinit seen xs j) ∧
        (timed get catalog nextCall D root (prio A)).2 = true ∧
        (∀ c o, Action.invoke c o ∈ (timed get catalog nextCall D root (prio A)).1 →
          P₀.kind o ∉ V.retainedBirthTypes M (actualBirthType hinit seen xs)) ∧
        ∃ ev : AssayEvidence P₀ V offers M xs,
          ev.block.Sublist xs ∧ ev.root = root ∧ ev.block = (timed get catalog nextCall D root (prio A)).1 ∧
          ev.port.focus = {V.bornEdge j false,V.bornEdge j true} := by
  intro P₀ get hHost H V M F i j b d hStep hT
  let hc := (hPref ▸ timedBook_causal get catalog nextCall D t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  obtain ⟨u,v,c,o,hx,hLab,hFresh,hFocus,T₀,hParent,hBirth⟩ :=
    H.native_pair_at_chain_link P₀ hHost hc hCanon hSeed hEnabled hRootSeed offers hO i j b d hStep hT
  have hActual := H.actual_fresh_owner_type P₀ hHost hx hCanon hSeed i hFresh hLab b
  have hm : Action.invoke c o ∈ xs := hx.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨early,gap,late,hPass,hEq⟩ := timedBook_stopped_common_fuel_preceding get catalog nextCall D t cs
    hNo (timed_canonical_book_nodup get D t cs hDistinct hDepth) ⟨zs,hPref.symm⟩ hm
  have hCon := H.block_context P₀ hHost hc hEq hCanon hSeed hEnabled hRootSeed offers hO
  let ev := AssayEvidence.native_pair P₀ V offers hFocus hParent hBirth hStep hT hActual prio D
    hCon (canonical_catalog_type_injective hinit)
  have hFwd := native_pair_timed_forward P₀ V offers hFocus hParent hBirth hStep hT hActual prio D
    hCon.2.1 hCon.2.2.1 hCon.2.2.2.1
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hTyI : V.ownsType (V.bornEdge i b) (actualBirthType hinit seen xs i) := ⟨i,b,rfl,hTy i⟩
  have hParent' : T₀ = actualBirthType hinit seen xs j := offer_eq_of_verts_eq (hBirth.trans (hTy j).symm)
  refine ⟨P₀.kind o,c,V.ownsType_unique hActual hTyI,hParent' ▸ hParent,hPass,?_ ,ev,?_ ,rfl,rfl,rfl⟩
  · exact repair_assay_does_not_invoke_retained_types P₀ V M _ hTy hFwd.2.2
  · change (timed get catalog nextCall D c (get o)).1 <+ xs
    rw [hEq]
    exact ((List.prefix_append _ _).sublist).trans ((List.suffix_append _ _).sublist)

end Canonical
end JSP960.BookJointSurvival.Timeline

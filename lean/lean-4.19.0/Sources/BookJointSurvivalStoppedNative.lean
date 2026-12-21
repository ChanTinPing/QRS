module

public import BookJointSurvivalCapture
@[expose] public section

/-! Actual eligible chains contribute the native paired preceding assay
on the same chronological sample, including when that sample is stopped
at the first extra-budget overshoot. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation
open scoped List

variable {O C V : Type*} [LinearOrder V]

omit [LinearOrder V] in
theorem prefix_through_unique_event {A : Type*} {p q xs : List A} {a : A}
    (hN : (p++a::q).Nodup) (hP : xs <+: p++a::q) (hm : a ∈ xs) :
    p++[a] <+: xs := by
  have hn : a ∉ p := fun ha =>
    (List.nodup_append.mp hN).2.2 _ ha _ List.mem_cons_self rfl
  have hl : p.length+1 ≤ xs.length := by
    by_contra hB
    have hx : xs.length ≤ p.length := by omega
    exact hn ((List.prefix_of_prefix_length_le hP (List.prefix_append p (a::q)) hx).subset hm)
  have hQ : p++[a] <+: p++a::q := ⟨q,by simp [List.append_assoc]⟩
  exact List.prefix_of_prefix_length_le hQ hP (by simpa only [List.length_append,List.length_singleton] using hl)

theorem timedBook_stopped_preceding_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) (xs : List (Action C O))
    (hN : (timedBook get catalog next fuel t cs).1.Nodup)
    (hPrefix : xs <+: (timedBook get catalog next fuel t cs).1)
    {d : C} {o : O} (ho : Action.invoke d o ∈ xs) :
    ∃ j ≤ fuel, ∃ early gap late,
      (timed get catalog next j d (get o)).2 = true ∧
      xs = early ++ (timed get catalog next j d (get o)).1 ++ gap ++ Action.invoke d o :: late := by
  obtain ⟨j,hj,u,v,w,hPass,he⟩ :=
    timedBook_reached_preceding_block get catalog next fuel t cs (hPrefix.subset ho)
  rw [he] at hN hPrefix
  obtain ⟨zz,hz⟩ := prefix_through_unique_event hN hPrefix ho
  exact ⟨j,hj,u,v,zz,hPass,by simpa [List.append_assoc] using hz.symm⟩

variable {g : Graph} {os : List Offer} {Root : Type*} {L : ℕ}

theorem canonical_stopped_native_assay
    (hinit : ∀ T ∈ os, Eligible g T)
    (get : Address Root g os L → ℝ) (fuel : ℕ) (t : ℝ)
    (cs : List (Call Root g os L)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, fuel + c.history.back.length ≤ L+1)
    {xs zs : List (Action (Call Root g os L) (Address Root g os L))}
    (hPrefix : (timedBook get catalog nextCall fuel t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os L hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let snapshot := ((hPrefix ▸ timedBook_safe P₀ get fuel t cs seen hRoots :
      Chronology P₀ seen (xs++zs)).prefix P₀).birthLog P₀ hHost hCanon hSeed
    let M := snapshot.repairMarks offers
    let F := snapshot.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P₀ xs)).length) (b d : Bool),
      F.step (snapshot.bornEdge j d) (snapshot.bornEdge i b) →
      j ∉ snapshot.retainedTwins M →
      ∃ (o : Address Root g os L) (c : Call Root g os L) (k : ℕ),
        k ≤ fuel ∧ (physicalCall c).focus = {snapshot.bornEdge j false,snapshot.bornEdge j true} ∧
        (timed get catalog nextCall k c (get o)).2 = true ∧
        ∃ early gap late, xs =
          early ++ (timed get catalog nextCall k c (get o)).1 ++ gap ++ Action.invoke c o::late := by
  intro P₀ hHost snapshot M F i j b d hStep hT
  let H := (hPrefix ▸ timedBook_safe P₀ get fuel t cs seen hRoots : Chronology P₀ seen (xs++zs)).prefix P₀
  let hC := (hPrefix ▸ timedBook_causal get catalog nextCall fuel t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  obtain ⟨u,v,c,o,hx,_,_,hFocus,_⟩ :=
    H.native_pair_at_chain_link P₀ hHost hC hCanon hSeed hEnabled hRootSeed offers hO i j b d hStep hT
  have hm : Action.invoke c o ∈ xs := hx.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨k,hk,early,gap,late,hPass,he⟩ := timedBook_stopped_preceding_block get catalog nextCall
    fuel t cs xs (timed_canonical_book_nodup get fuel t cs hDistinct hDepth) ⟨zs,hPrefix.symm⟩ hm
  exact ⟨o,c,k,hk,hFocus,hPass,early,gap,late,he⟩

end JSP960.BookJointSurvival.Timeline

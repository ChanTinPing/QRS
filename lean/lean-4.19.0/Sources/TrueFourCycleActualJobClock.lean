module

public import TrueFourCycleLocalJobBirthClock
@[expose] public section

/-! True local job ordering for a born physical focus. No comparison
is made across two different raw tapes: a focus not yet covered at
the beginning of this job cannot appear in a relevant earlier
invocation in another job. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

private theorem current_job_invoke_of_novel_focus
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    {seen : Finset ℕ} {prevActs tail full : List (Action C O)}
    (hCh : Chronology P seen full)
    (hsplit : full = prevActs ++ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 ++ tail)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1.length)
    (he : e ∈ (P.data c).focus) :
    Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 := by
  let block := (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1
  have hEnd : early.length < prevActs.length + block.length := hLim
  have hStart : prevActs.length ≤ early.length := by
    by_contra! h
    have hp : prevActs <+: full := ⟨block++tail,by simpa [block,List.append_assoc] using hsplit.symm⟩
    have hE : early <+: full := ⟨Action.invoke c o::late,hAt.symm⟩
    have hEP : early <+: prevActs := by
      rw [List.prefix_iff_eq_take.mp hE,List.prefix_iff_eq_take.mp hp]
      exact List.take_prefix_take_left h.le
    obtain ⟨rest,hr⟩ := hEP
    have hIn : advance P seen early ⊆ advance P seen prevActs := by
      rw [← hr,advance_append]
      exact advance_extends P _ _
    have heNow := ((hAt ▸ hCh : Chronology P seen
      (early++Action.invoke c o::late)).at_invoke P).2 e he
    exact hnovel.elim (fun h₁ => h₁ (hIn heNow.1)) (fun h₂ => h₂ (hIn heNow.2))
  have hNth : full[early.length]? = some (Action.invoke c o) := by
    rw [hAt,List.getElem?_append_right le_rfl]
    simp
  rw [show full = prevActs ++ (block ++ tail) from by simpa only [List.append_assoc] using hsplit,
    List.getElem?_append_right hStart,List.getElem?_append_left (show early.length-prevActs.length < block.length by omega)] at hNth
  exact List.mem_of_getElem? hNth

/-- If the unmarked physical focus was not available at this job's
start, the decreasing earlier-birth comparison uses only this
job's genuine raw tape. It remains valid when other jobs precede
or follow it in the full observed geometry. -/
theorem actual_job_unmarked_focus_birth_clock
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 ++ tail)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1.length)
    (he : e ∈ (P.data c).focus) :
    let L := hCh.birthLog P hHost hCanon hSeed
    e ∉ L.repairMarks offers →
    ∀ T, L.ownsType e T → prio (P.kind o) < prio T := by
  dsimp only
  refine invocation_below_unmarked_birth_local_job P hHost hCh hCa hCanon hSeed hEnabled hRoots
    offers hOffer prio rootTime e _ ?_ early late c o hAt hLim he
  intro early' late' c' o' hAt' hLim' he'
  have hM := current_job_invoke_of_novel_focus P prio rootTime fuel root hCh hsplit e hnovel
    hAt' hLim' he'
  have hCut : rootTime = actualCut P prio rootTime root := by simp [actualCut,hRoot]
  exact timed_invocation_cut P prio rootTime fuel root rootTime hCut c' o' hM

end
end JSP960.TrueFourCycle


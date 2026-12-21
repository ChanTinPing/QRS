module

public import TrueFourCycleRestoreMeasuredFirstRead
public import TrueFourCycleRestoreNativeZeroExtra
public import BookJointSurvivalZeroCanonical
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.VisitUnique JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open PhysicalInvocation
noncomputable section

variable {O C : Type*}

/-- All declared root traces, with no auxiliary early-stop at the first dead root. -/
def restoreCompleteWord (get : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (t : ℝ) :
    List C→List (Action C O)
  | [] => []
  | c::cs => (timed get cat next k c t).1 ++ restoreCompleteWord get cat next k t cs

theorem restore_completeWord_reads (get : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (t : ℝ)
    (cs : List C) :
    reads (restoreCompleteWord get cat next k t cs) =
      ((restoreAllScanners (cat ∘ next) k t (cs.map cat)).run get).1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hHead : reads (timed get cat next k c t).1 =
        ((Eager.scanner (cat ∘ next) k t (cat c)).run get).1 :=
      congrArg Prod.fst (timed_reads get cat next k c t)
    simp only [restoreCompleteWord, reads_append, List.map_cons, restore_all_scanners_cons, ih, hHead]

theorem restore_completeWord_source (get : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (t : ℝ)
    (cs : List C) {a : Action C O} (ha : a∈restoreCompleteWord get cat next k t cs) :
    ∃ c∈cs,a∈(timed get cat next k c t).1 := by
  induction cs with
  | nil => simp [restoreCompleteWord] at ha
  | cons c cs ih =>
    rcases List.mem_append.mp ha with h|h
    · exact ⟨c,List.mem_cons_self,h⟩
    · obtain ⟨d,hd,hA⟩ := ih h
      exact ⟨d,List.mem_cons_of_mem _ hd,hA⟩

theorem restore_completeWord_chronology {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (get : O→ℝ) (k : ℕ) (t : ℝ)
    (cs : List C) (seen : Finset ℕ) (hRoots : ∀ c∈cs,coversFocus seen (P.data c).focus) :
    Chronology P seen (restoreCompleteWord get P.catalog P.next k t cs) := by
  induction cs generalizing seen with
  | nil => exact .nil _
  | cons c cs ih =>
    apply Chronology.append P (timed_safe P get k c t seen (hRoots c List.mem_cons_self))
    apply ih
    intro d hd
    exact (hRoots d (List.mem_cons_of_mem _ hd)).mono (advance_extends P _ _)

theorem restore_completeWord_causal (get : O→ℝ) (cat : C→List O) (next : O→C)
    (k : ℕ) (t : ℝ) (cs : List C) (s : Ready C O)
    (hroots : ∀ c∈cs,c∈s.1) :
    Causal next s (restoreCompleteWord get cat next k t cs) := by
  induction cs generalizing s with
  | nil => exact .nil _
  | cons c cs ih =>
    have hc := timed_causal get cat next k c t s (hroots c List.mem_cons_self)
    apply hc.append
    exact ih _ (fun d hd=>(memory_extends next s _).1 (hroots d (List.mem_cons_of_mem _ hd)))

section Canonical
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local notation "Addr" => Address Root g os B
local notation "CallR" => Call Root g os B

theorem restore_completeWord_nodup (get : Addr→ℝ) (k : ℕ) (t : ℝ) (cs : List CallR)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c∈cs,k+c.history.back.length≤B+1) :
    (restoreCompleteWord get catalog nextCall k t cs).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    have hF := congrArg Prod.fst (timed_forget get catalog nextCall k c t)
    change (timed get catalog nextCall k c t).1.map forgetCaller = (canonicalVisits c k t get).1 at hF
    have hHere : (timed get catalog nextCall k c t).1.Nodup := by
      have h := canonicalVisits_nodup c k t get (hDepth c List.mem_cons_self)
      rw [←hF] at h
      exact h.of_map _
    obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hDistinct
    apply hHere.append (ih hTail (fun d hd=>hDepth d (List.mem_cons_of_mem _ hd)))
    apply List.disjoint_left.mpr
    intro a ha hb
    obtain ⟨d,hd,hD⟩ := restore_completeWord_source get catalog nextCall k t cs hb
    have hEq := (timed_canonical_action_root get k t c ha).symm.trans
      (timed_canonical_action_root get k t d hD)
    exact hNot (hEq.symm ▸ List.mem_map_of_mem hd)

theorem restore_native_completeWord_noConflict
    (hinit : ∀ T∈os,Eligible g T) (get : Addr→ℝ) (k : ℕ) (t : ℝ) (cs : List CallR)
    (seed : Finset Edge) (seen : Finset ℕ) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (hEnabled : ∀ T∈os, enabled seed T=true)
    (hDistinct : (cs.map Call.root).Nodup) (hDepth : ∀ c∈cs,k+c.history.back.length≤B+1)
    (hRoots : ∀ c∈cs,coversFocus seen (physicalCall c).focus)
    (hDis : ∀ c∈cs,∀ d∈cs,c≠d → Disjoint (physicalCall c).focus (physicalCall d).focus)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (restoreCompleteWord get catalog nextCall k t cs)=∅) :
    NoConflict (fun o : Addr=>o.2.val)
      ((restoreAllScanners (catalog ∘ nextCall) k t (cs.map catalog)).run get).1 := by
  let P := actualPresentation Root g os B hinit
  have hPhys := zero_extra_physical_reads_unique P
    (fun T hT e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he)))
    (restore_completeWord_chronology P get k t cs seen hRoots)
    (restore_completeWord_causal get catalog nextCall k t cs ({c | c∈cs},∅) (fun _ hm=>hm))
    hCanon hSeed (fun c o ho=>hEnabled o.2.val (P.sound c o ho).1)
    (by
      intro c o p ho hp he
      have h1 := (catalog_mem.mp ho).1.trans (catalog_mem.mp hp).1.symm
      exact Prod.ext h1 (Subtype.ext he))
    hRoots hDis hZero (restore_completeWord_nodup get k t cs hDistinct hDepth)
  rw [←restore_completeWord_reads get catalog nextCall k t cs]
  intro o ho p hp hKind
  obtain ⟨c,hc⟩ := mem_reads_iff.mp ho
  obtain ⟨d,hd⟩ := mem_reads_iff.mp hp
  exact congrArg Prod.snd (hPhys c o d p hc hd hKind)

end Canonical
end
end JSP960.TrueFourCycle

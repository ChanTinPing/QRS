module

public import BookJointSurvivalPreceding
public import BookJointSurvivalRepeatGeometry
@[expose] public section

/-!
Static cut programs are reconstructed from selected real chronological
invocations and from untouched positive roots. A candidate appearing in
its eager list is not by itself used as a successful invocation.
-/

namespace JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open MeasureTheory Set

variable {O V : Type*} [LinearOrder V]

/-- With a fixed selected time and a fixed subset of the original
candidate list, every desired check before that time must have completed
before the actual call on the selected candidate. -/
theorem selected_invocation_recovers_cut
    (get : O → V) (call : O → V → Program O V Bool)
    (parentTime : V) (catalog : List O) (keep : O → Bool)
    (early late : List (O × V)) (picked : O) (time : V)
    (hCat : (catalog.map (fun o => (o,get o))).Perm (early++(picked,time)::late))
    (hOrder : (early++(picked,time)::late).Pairwise (fun a b => a.2 ≤ b.2))
    (hPicked : invokedAt get call parentTime (early++(picked,time)::late) early.length) :
    ((eagerStep call time (catalog.filter keep)).run get).2 = true := by
  obtain ⟨hTime,hEarly⟩ := (invokedAt_append_iff get call parentTime
    early late picked time).mp hPicked
  have hLate := (List.pairwise_cons.mp ((List.pairwise_append.mp hOrder).2.1)).1
  apply (eagerStep_survives_iff _ _ _ _).mpr
  intro o ho hoTime
  have hm : (o,get o) ∈ early++(picked,time)::late :=
    hCat.mem_iff.mp (List.mem_map.mpr ⟨o,List.mem_of_mem_filter ho,rfl⟩)
  have hE : (o,get o) ∈ early := by
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · rcases List.mem_cons.mp hm with he | he
      · have hEq := congrArg Prod.snd he
        exact (hoTime.ne hEq).elim
      · exact (not_le_of_gt hoTime (hLate _ he)).elim
  exact hEarly (o,get o) hE (hoTime.trans hTime)

/-- The retained program is fixed after the core times/types are
selected. Later or other off-core candidates can be omitted by the
static Boolean filter; copying the saved prefix trace is not an oracle. -/
structure CutSpec (O V : Type*) where
  time : V
  catalog : List O
  keep : O → Bool

/-- A certificate is either a full positive root, or a genuine invocation
in another call giving the required chronological prefix. -/
def CutSpec.certified (d : CutSpec O V) (get : O → V) (children : O → List O) (fuel : ℕ) : Prop :=
  ((scanner children (fuel+1) d.time d.catalog).run get).2 = true ∨
  ∃ parentTime : V, ∃ early late : List (O × V), ∃ picked : O,
    (d.catalog.map (fun o => (o,get o))).Perm (early++(picked,d.time)::late) ∧
    (early++(picked,d.time)::late).Pairwise (fun a b => a.2 ≤ b.2) ∧
    invokedAt get (fun o v => scanner children fuel v (children o)) parentTime
      (early++(picked,d.time)::late) early.length

theorem CutSpec.passes_after_retained_pruning (d : CutSpec O V) (get : O → V)
    (children : O → List O) (fuel : ℕ) (h : d.certified get children fuel) :
    ((scanner children (fuel+1) d.time (d.catalog.filter d.keep)).run get).2 = true := by
  rcases h with h | ⟨t,early,late,o,hCat,hOrder,hInv⟩
  · have hAll := (scanner_succ_survives_iff children fuel d.time d.catalog get).mp h
    exact (scanner_succ_survives_iff children fuel d.time (d.catalog.filter d.keep) get).mpr
      (fun o ho ht => hAll o (List.mem_of_mem_filter ho) ht)
  · exact selected_invocation_recovers_cut get (fun o v => scanner children fuel v (children o))
      t d.catalog d.keep early late o d.time hCat hOrder hInv

def cutRoots (checks : List (CutSpec O V)) : List (V × List O) :=
  checks.map (fun d => (d.time,d.catalog.filter d.keep))

/-- All selected checks can actually be rerun as one fixed program with
the prescribed times. Its success contains every history certifying
these checks; it never asks whether that history actually conformed. -/
theorem cut_program_passes (checks : List (CutSpec O V)) (get : O → V)
    (children : O → List O) (fuel : ℕ)
    (hAll : ∀ d ∈ checks, d.certified get children fuel) :
    ((book children (fuel+1) (cutRoots checks)).run get).2 = true := by
  apply (book_survives_iff children (fuel+1) (cutRoots checks) get).mpr
  intro d hd
  obtain ⟨spec,hSpec,rfl⟩ := List.mem_map.mp hd
  exact spec.passes_after_retained_pruning get children fuel (hAll spec hSpec)

variable {K : Type*} [DecidableEq O] [DecidableEq K] [Fintype O] [Fintype K]

/-- A genuine conforming class may have more restrictions than these
necessary root/preceding checks. After the fixed core pins have been
substituted, keep its own no-shared-off-core-type condition only on the
left; private references on the right are fully independent. -/
theorem genuine_cut_mass_le_private (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (pins : K → Option ℝ) (children : O → List O)
    (fuel : ℕ) (checks : List (CutSpec O ℝ)) (conforming : Set (Tape O K ℝ))
    (hCert : ∀ x ∈ conforming, ∀ d ∈ checks,
      d.certified (fun o => (pins (kind o)).getD (x (.inr (kind o)))) children fuel)
    (hFresh : ∀ x ∈ conforming, NoConflict kind
      ((freeze (pins ∘ kind) (book children (fuel+1) (cutRoots checks))).run
        (fun o => x (.inr (kind o)))).1) :
    PriorityClockLaw.clockMeasure μ conforming ≤
      PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
        ((freeze (pins ∘ kind) (book children (fuel+1) (cutRoots checks))).run
          (fun o => x (.inl o))).2 = true} := by
  apply (measure_mono ?_).trans
    (atomless_eager_frozen_upper μ kind pins children (fuel+1) (cutRoots checks)
      (fun result => result.2 = true))
  intro x hx
  refine ⟨?_,hFresh x hx⟩
  rw [run_freeze]
  exact cut_program_passes checks _ children fuel (hCert x hx)

end JSP960.BookJointSurvival.FirstRead


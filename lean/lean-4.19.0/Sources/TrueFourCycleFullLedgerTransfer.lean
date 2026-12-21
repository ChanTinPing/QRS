module

public import TrueFourCycleLedgerScanner
@[expose] public section

/-! Exact signed first-read transfer with a test on the full physical
geometry. A clean-sector filter may inspect entered branches, the
canonical selected core and all passive eager reads, not just the
six Boolean answers. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline FirstRead
open MeasureTheory
noncomputable section

variable {O C R : Type*}

structure LedgerJob (O C : Type*) where
  slot : O → Bool
  root : C
  horizon : ℝ

def ownedLedgerJob {d : ℕ} (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (J : LedgerJob O C) :
    Program (OwnedAddress d R) ℝ (FullLedger C O) :=
  relabelProgram (fun o => ownedAddress kind owner core (o,J.slot o))
    (ledgerScanner catalog next fuel J.root J.horizon)

def collectProgram {X A : Type*} : List (Program X ℝ A) → Program X ℝ (List A)
  | [] => .stop []
  | P :: rest => bind P fun a => bind (collectProgram rest) fun as => .stop (a::as)

theorem collectProgram_run {X A : Type*} (Ps : List (Program X ℝ A)) (get : X → ℝ) :
    (collectProgram Ps).run get =
      (Ps.flatMap (fun P => (P.run get).1),Ps.map (fun P => (P.run get).2)) := by
  induction Ps with
  | nil => rfl
  | cons P rest ih =>
    simp [collectProgram,run_bind,Program.run,ih]

def ownedLedgerBatch {d : ℕ} (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (Js : List (LedgerJob O C)) :
    Program (OwnedAddress d R) ℝ (List (FullLedger C O)) :=
  collectProgram (Js.map (ownedLedgerJob kind owner core catalog next fuel))

theorem ownedLedgerJob_run {d : ℕ} (get : OwnedAddress d R → ℝ)
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (J : LedgerJob O C) :
    let key := fun o => ownedAddress kind owner core (o,J.slot o)
    let b := timed (get ∘ key) catalog next fuel J.root J.horizon
    (ownedLedgerJob kind owner core catalog next fuel J).run get =
      ((reads b.1).map key,b) := by
  simp only [ownedLedgerJob,run_relabelProgram,ledgerScanner_run_exact]

private theorem ownedLedgerJob_fibers {X : Type*} [MeasurableSpace X] [Fintype O] [Countable C]
    {d : ℕ} (get : X → OwnedAddress d R → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (J : LedgerJob O C) :
    MeasurableFibers (fun x => (ownedLedgerJob kind owner core catalog next fuel J).run (get x)) := by
  let key := fun o => ownedAddress kind owner core (o,J.slot o)
  have hp := timed_fibers (fun x o => get x (key o)) (fun o => hGet (key o))
    catalog next fuel J.root (fun _ => J.horizon) measurable_const
  have hm := hp.comp (fun b => ((reads b.1).map key,b))
  simpa only [ownedLedgerJob_run,key,Function.comp_def] using hm

private theorem collectProgram_fibers {X Y A : Type*} [MeasurableSpace Y] [Countable X] [Countable A]
    (get : Y → X → ℝ) (Ps : List (Program X ℝ A))
    (hPs : ∀ p ∈ Ps, MeasurableFibers (fun y => p.run (get y))) :
    MeasurableFibers (fun y => (collectProgram Ps).run (get y)) := by
  induction Ps with
  | nil => exact MeasurableFibers.const ([],[])
  | cons p ps ih =>
    have hP := hPs p (List.mem_cons_self ..)
    have hQ := ih (fun x hx => hPs x (List.mem_cons_of_mem _ hx))
    simp only [collectProgram,run_bind,Program.run,List.append_nil]
    refine hP.select (g := fun w y => (w.1 ++ ((collectProgram ps).run (get y)).1,
      w.2 :: ((collectProgram ps).run (get y)).2)) ?_
    intro w
    exact hQ.comp (fun b => (w.1 ++ b.1,w.2::b.2))

theorem ownedLedgerBatch_fibers {X : Type*} [MeasurableSpace X]
    [Fintype O] [Countable C] [Fintype R]
    {d : ℕ} (get : X → OwnedAddress d R → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (Js : List (LedgerJob O C)) :
    MeasurableFibers (fun x => (ownedLedgerBatch kind owner core catalog next fuel Js).run (get x)) := by
  apply collectProgram_fibers
  intro p hp
  obtain ⟨J,_,rfl⟩ := List.mem_map.mp hp
  exact ownedLedgerJob_fibers get hGet kind owner core catalog next fuel J

/-- Arbitrary joint signed readout of the hidden marked ledgers.
Fixed core values are inserted before the measured comparison. On
both true and independent sides, no clean-path event is conditioned
on after the fact: the score is zero away from the clean sector. -/
theorem frozen_ownedLedgerBatch_signed_exact
    [Fintype O] [Countable C] [Fintype R] [DecidableEq R]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℕ}
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (pins : (Fin d × Bool) → Option ℝ)
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (Js : List (LedgerJob O C))
    (score : List (OwnedAddress d R) × List (FullLedger C O) → ℝ) :
    let P := freeze (pins ∘ physicalOfOwned) (ownedLedgerBatch kind owner core catalog next fuel Js)
    (∫ x, physicalSigned physicalOfOwned P score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned physicalOfOwned P score x ∂(PriorityClockLaw.clockMeasure μ) := by
  dsimp only
  let p := ownedLedgerBatch kind owner core catalog next fuel Js
  let I₀ := OwnedAddress d R ⊕ (Fin d × Bool)
  let pin₀ := pins ∘ (physicalOfOwned : OwnedAddress d R → Fin d × Bool)
  have hm (g : (I₀ → ℝ) → OwnedAddress d R → ℝ) (hg : ∀ q, Measurable (fun x => g x q)) :
      MeasurableFibers (fun x => (freeze pin₀ p).run (g x)) := by
    let g' (x : I₀ → ℝ) (q : OwnedAddress d R) := (pin₀ q).getD (g x q)
    have hg' (q : OwnedAddress d R) : Measurable (fun x => g' x q) := by
      cases hp : pin₀ q
      · simpa [g',hp] using hg q
      · simp [g',hp,measurable_const]
    have h := ownedLedgerBatch_fibers g' hg' kind owner core catalog next fuel Js
    simpa only [run_freeze,Function.comp_def,pin₀,p,g'] using
      h.comp (fun z => (z.1.filter (fun o => (pin₀ o).isNone),z.2))
  apply continuous_signed_exact_of_measurable_fibers μ
  · exact (hm (fun x o => x (.inr (physicalOfOwned o))) (fun o => measurable_pi_apply _)).comp Prod.fst
  · exact hm (fun x o => x (.inl o)) (fun o => measurable_pi_apply _)

end
end JSP960.TrueFourCycle


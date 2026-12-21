module

public import TrueFourCycleFullLedgerTransfer
public import TrueFourCycleActualNamedCoreCover
public import TrueFourCycleNativeConnectedPhysicalBraces
@[expose] public section

/-! The certificate diagnostic and the first-read change of variables
run the same six-world clock reads. Their full ledgers can be used
as a geometric filter without losing the original Boolean signs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory
noncomputable section

variable {O C R : Type*}

def markedBraceJobs {d : ℕ} (kind : O→Fin d) (i : Fin d)
    (a b c : C) (t₁ t₂ t₃ : ℝ) : List (LedgerJob O C) :=
  [⟨fun _ => false,a,t₁⟩,⟨pivotSlot kind i,a,t₁⟩,
    ⟨hybridSlot kind (i.val+1),b,t₂⟩,⟨hybridSlot kind i.val,b,t₂⟩,
    ⟨hybridSlot kind (i.val+1),c,t₃⟩,⟨hybridSlot kind i.val,c,t₃⟩]

def ledgerBraceBits : List Bool → BraceBits
  | [a,a',b,b',c,c'] => (a,a',b,b',c,c')
  | _ => (false,false,false,false,false,false)

private theorem ownedLedgerJob_project {d : ℕ} (get : OwnedAddress d R → ℝ)
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (catalog : C → List O) (next : O → C) (fuel : ℕ) (J : LedgerJob O C) :
    let key := fun o => ownedAddress kind owner core (o,J.slot o)
    let ledger := (ownedLedgerJob kind owner core catalog next fuel J).run get
    let b := (scanner (catalog ∘ next) fuel J.horizon (catalog J.root)).run (get ∘ key)
    (ledger.1,ledger.2.2) = (b.1.map key,b.2) := by
  dsimp only
  rw [ownedLedgerJob_run]
  dsimp only
  let key := fun o => ownedAddress kind owner core (o,J.slot o)
  exact congrArg (fun b : List O×Bool => (b.1.map key,b.2))
    (timed_reads (get ∘ key) catalog next fuel J.root J.horizon)

theorem ownedLedgerBatch_markedBrace_project {d : ℕ} (get : OwnedAddress d R → ℝ)
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d)) (i : Fin d)
    (catalog : C → List O) (next : O → C) (fuel : ℕ)
    (a b c : C) (t₁ t₂ t₃ : ℝ) :
    let ledger := (ownedLedgerBatch kind owner core catalog next fuel
      (markedBraceJobs kind i a b c t₁ t₂ t₃)).run get
    let bits := (ownedActivePassiveBits kind owner core i
      (scanner (catalog ∘ next) fuel t₁ (catalog a))
      (scanner (catalog ∘ next) fuel t₂ (catalog b))
      (scanner (catalog ∘ next) fuel t₃ (catalog c))).run get
    (ledger.1,ledgerBraceBits (ledger.2.map Prod.snd))=bits := by
  intro ledger bits
  let key := ownedAddress kind owner core
  let run (J : LedgerJob O C) :=
    ((scanner (catalog ∘ next) fuel J.horizon (catalog J.root)).run
      (fun o => get (key (o,J.slot o))))
  let action (J : LedgerJob O C) := (ownedLedgerJob kind owner core catalog next fuel J).run get
  have h (J : LedgerJob O C) :
      ((action J).1,(action J).2.2) =
      ((run J).1.map (fun o => key (o,J.slot o)),(run J).2) :=
    ownedLedgerJob_project get kind owner core catalog next fuel J
  have hFirst (J : LedgerJob O C) : (action J).1=(run J).1.map (fun o => key (o,J.slot o)) :=
    congrArg Prod.fst (h J)
  have hSecond (J : LedgerJob O C) : (action J).2.2=(run J).2 :=
    congrArg Prod.snd (h J)
  unfold ledger bits ownedLedgerBatch
  rw [collectProgram_run]
  simp only [markedBraceJobs,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,ledgerBraceBits]
  change _ = _
  simp only [ownedActivePassiveBits,run_relabelProgram,compiledActivePassiveBits,run_bind,
    logicalBoolPlane,Function.comp_apply,Program.run,List.append_nil,List.map_append,
    List.map_map,Function.comp_def]
  simp only [show ∀ J, (ownedLedgerJob kind owner core catalog next fuel J).run get=action J from fun _ => rfl,
    hFirst,hSecond,run,key,Function.comp_def]
  
end
end JSP960.TrueFourCycle


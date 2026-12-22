module

public import TrueFourCycleGenuineSeriesWitness
public import TrueFourCycleMarkedPathEnrolled
@[expose] public section

/-! Identify the exact six sweeps of a polarized covariance brace with
the fixed two-master-array job policy consumed by the priced mixed
certificate. The policy depends on the physical pivot rank, never
on the sampled mark values. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def braceTapeEquiv {d : ℕ} {os : List Offer} (label : Fin d ≃ OfferType os) :
    Fin d × Bool ≃ OfferType os × Fin 2 :=
  label.prodCongr finTwoEquiv.symm

def braceTape {d : ℕ} {os : List Offer} (label : Fin d ≃ OfferType os)
    (x : OfferType os × Fin 2 → ℝ) : RawTwoTape d := x ∘ braceTapeEquiv label

theorem braceTape_preserving {d : ℕ} {os : List Offer} (label : Fin d ≃ OfferType os)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (braceTape label) (PriorityClockLaw.clockMeasure μ)
      (PriorityClockLaw.clockMeasure μ) :=
  FirstRead.clock_marginal_embedding μ (braceTapeEquiv label).toEmbedding

def liftBracePick {d : ℕ} {os : List Offer} (label : Fin d ≃ OfferType os)
    (fallback : Fin d) (f : Fin d → Bool) (T : Offer) : Fin 2 :=
  finTwoEquiv.symm (f (if h : T ∈ os.toFinset then label.symm ⟨T,h⟩ else fallback))

theorem brace_hybrid_slot_eq {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : OfferType os × Fin 2 → ℝ)
    (f : Fin d → Bool) :
    queryClock label (fun j => braceTape label x (j,f j)) =
      rawReplicaPriority os x (liftBracePick label i f) := by
  funext T
  by_cases h : T ∈ os.toFinset
  · simp [queryClock,rosterClock,rawReplicaPriority,h,braceTape,braceTapeEquiv,liftBracePick]
  · simp [queryClock,rosterClock,rawReplicaPriority,h]

theorem brace_swapped_full_slot_eq {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : OfferType os × Fin 2 → ℝ) :
    queryClock label (hybrid (pointSwap i (braceTape label x)) d) =
      rawReplicaPriority os x (liftBracePick label i (fun j => decide (j = i))) := by
  have h (j : Fin d) : pointSwapIndex i (j,false) = (j,decide (j = i)) := by
    by_cases he : j = i
    · subst j
      simp [pointSwapIndex]
    · simp only [pointSwapIndex,he,decide_false]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hh; exact he (congrArg Prod.fst hh)
      · intro hh; exact he (congrArg Prod.fst hh)
  have hEq : hybrid (pointSwap i (braceTape label x)) d =
      fun j => braceTape label x (j,decide (j = i)) := by
    funext j
    simp only [hybrid,j.isLt,ite_true,pointSwap_apply,h]
  rw [hEq]
  exact brace_hybrid_slot_eq label i x _

def sixBracePick {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (k : Fin 6) : Offer → Fin 2 :=
  ![liftBracePick label i (fun _ => false),
    liftBracePick label i (fun j => decide (j = i)),
    liftBracePick label i (fun j => if j.val < i.val+1 then false else true),
    liftBracePick label i (fun j => if j.val < i.val then false else true),
    liftBracePick label i (fun j => if j.val < i.val+1 then false else true),
    liftBracePick label i (fun j => if j.val < i.val then false else true)] k

theorem six_brace_jobs_are_exactly_rawReplica
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {d : ℕ} (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) (a b c : C) (t₁ t₂ t₃ : ℝ) :
    let jobs := mixedActualBraceJobs P label i (braceTape label x) a b c t₁ t₂ t₃
    let len : jobs.length = 6 := rfl
    ∀ k : Fin 6, (jobs.get (Fin.cast len.symm k)).get =
      rawReplicaPriority os x (sixBracePick label i k) ∘ P.kind := by
  intro jobs len k
  have hm (f : Fin d → Bool) :=
    congrArg (fun f : Offer → ℝ => f ∘ P.kind) (brace_hybrid_slot_eq label i x f)
  have hs :=
    congrArg (fun f : Offer → ℝ => f ∘ P.kind) (brace_swapped_full_slot_eq label i x)
  have hf : hybrid (braceTape label x) d = fun j => braceTape label x (j,false) := by
    funext j
    simp only [hybrid,j.isLt,ite_true]
  fin_cases k
  · change queryClock label (hybrid (braceTape label x) d) ∘ P.kind = _
    rw [hf]
    exact hm _
  · exact hs
  · exact hm (fun j => if j.val < i.val+1 then false else true)
  · exact hm (fun j => if j.val < i.val then false else true)
  · exact hm (fun j => if j.val < i.val+1 then false else true)
  · exact hm (fun j => if j.val < i.val then false else true)

end
end JSP960.TrueFourCycle


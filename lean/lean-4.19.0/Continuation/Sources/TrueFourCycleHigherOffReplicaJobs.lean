module

public import TrueFourCycleHigherOffLiteralDoubleExcess
public import TrueFourCycleCanonicalBraceInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffRootIndex (s : ℕ) (i : Fin (s+s)) : Fin s :=
  (finSumFinEquiv.symm i : Fin s ⊕ Fin s).elim id id

def higherOffReplicaIndex (s : ℕ) (i : Fin (s+s)) : Fin (s+1) :=
  (finSumFinEquiv.symm i : Fin s ⊕ Fin s).elim (fun _ => 0) Fin.succ

def higherOffPhysicalJob {Root : Type*} {g : Graph} {os : List Offer} {B s : ℕ}
    (roots : Fin s → Call Root g os B) (x : OfferType os × Fin (s+1) → ℝ)
    (i : Fin (s+s)) : MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
  ⟨fun o => rawReplicaPriority os x (fun _ => higherOffReplicaIndex s i) o.2.val,
    roots (higherOffRootIndex s i), 1⟩

def higherOffPhysicalJobs {Root : Type*} {g : Graph} {os : List Offer} {B s : ℕ}
    (roots : Fin s → Call Root g os B) (x : OfferType os × Fin (s+1) → ℝ) :=
  List.ofFn (higherOffPhysicalJob roots x)

@[simp] theorem higher_off_physical_jobs_length {Root : Type*} {g : Graph}
    {os : List Offer} {B s : ℕ} (roots : Fin s → Call Root g os B)
    (x : OfferType os × Fin (s+1) → ℝ) :
    (higherOffPhysicalJobs roots x).length=s+s := by
  simp [higherOffPhysicalJobs]

theorem higher_off_job_index_price_inputs {Root : Type*} {g : Graph} {os : List Offer}
    {B s : ℕ} (roots : Fin s → Call Root g os B) (x : OfferType os × Fin (s+1) → ℝ)
    (D : ℕ) (hX : Function.Injective x)
    (hNo : ∀ pick : Offer → Fin (s+1), ¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D)
    (i : Fin (s+s)) :
    let prio := rawReplicaPriority os x (fun _ => higherOffReplicaIndex s i)
    (higherOffPhysicalJob roots x i).get = (fun o=>prio o.2.val) ∧
      (higherOffPhysicalJob roots x i).root=roots (higherOffRootIndex s i) ∧
      (higherOffPhysicalJob roots x i).cutoff=1 ∧
      Function.Injective (fun o : OfferType os => prio o.val) ∧
      ¬rawOfferWalkWithin os.toFinset prio D := by
  intro prio
  exact ⟨rfl,rfl,rfl,rawReplicaPriority_injective_on_offers x hX _,hNo _⟩

theorem higher_off_canonical_jobs_price_inputs {Root : Type*} {g : Graph} {os : List Offer}
    {B s : ℕ} (roots : Fin s → Call Root g os B) (x : OfferType os × Fin (s+1) → ℝ)
    (offers : Finset Offer) (D : ℕ) (hX : Function.Injective x)
    (hNo : ∀ pick : Offer → Fin (s+1), ¬rawOfferWalkWithin offers (rawReplicaPriority os x pick) D) :
    let jobs := higherOffPhysicalJobs roots x
    let len : jobs.length=s+s := higher_off_physical_jobs_length roots x
    let slot (i : Fin jobs.length) : Offer→Fin (s+1) :=
      fun _ => higherOffReplicaIndex s (Fin.cast len i)
    (∀ J ∈ jobs, J.get = fun o => canonicalJobPriority J o.2.val) ∧
    (∀ J ∈ jobs, Function.Injective (fun T : OfferType os => canonicalJobPriority J T.val)) ∧
    (∀ J ∈ jobs, ¬rawOfferWalkWithin offers (canonicalJobPriority J) D) ∧
    (∀ i : Fin jobs.length, canonicalJobPriority (jobs.get i)=rawReplicaPriority os x (slot i)) := by
  intro jobs len slot
  have hG (i : Fin jobs.length) : (jobs.get i).get =
      (fun o => rawReplicaPriority os x (slot i) o.2.val) := by
    have hE : jobs.get i = higherOffPhysicalJob roots x (Fin.cast len i) := by
      change (List.ofFn (higherOffPhysicalJob roots x)).get i = _
      erw [List.get_ofFn]
      rfl
    rw [hE]
    rfl
  have hRaw (i : Fin jobs.length) :=
    canonicalJobPriority_of_raw (jobs.get i) x (slot i) (hG i)
  refine ⟨?_,?_,?_,hRaw⟩
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [←he,hRaw z]
    exact hG z
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [←he,hRaw z]
    exact rawReplicaPriority_injective_on_offers x hX _
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [←he,hRaw z]
    exact hNo _

#print axioms higher_off_canonical_jobs_price_inputs
#print axioms higher_off_job_index_price_inputs
end
end JSP960.TrueFourCycle

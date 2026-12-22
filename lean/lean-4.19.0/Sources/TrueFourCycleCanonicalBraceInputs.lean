module

public import TrueFourCycleActualBraceActivity
@[expose] public section

/-! The physical priority function of a canonical six-job sweep is
well defined even if two records happen to coincide. The catalogue
caller field never enters its raw coordinate selector. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def canonicalJobPriority {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (T : Offer) : ℝ :=
  if h : T ∈ os.toFinset then J.get (J.root,⟨T,h⟩) else 0

theorem canonicalJobPriority_of_raw {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ)
    (x : OfferType os × Fin W → ℝ) (pick : Offer → Fin W)
    (hGet : J.get = fun o => rawReplicaPriority os x pick o.2.val) :
    canonicalJobPriority J = rawReplicaPriority os x pick := by
  funext T
  by_cases h : T ∈ os.toFinset
  · simp only [canonicalJobPriority,h,dite_eq_left,hGet]
  · simp [canonicalJobPriority,rawReplicaPriority,h]

def actualSixCanonicalJobs {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) :
    List (MixedJob (Address Root g os B) (Call Root g os B) ℝ) :=
  mixedActualBraceJobs (actualPresentation Root g os B hinit) label i (braceTape label x) a b c t₁ t₂ t₃

theorem actualSixCanonicalJobs_length {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) :
    (actualSixCanonicalJobs hinit label i x a b c t₁ t₂ t₃).length = 6 := rfl

theorem canonical_six_recipe_all_inputs {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (x : OfferType os × Fin 2 → ℝ) (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ)
    (hX : Function.Injective x) (offers : Finset Offer) (k : ℕ)
    (hCap : ∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin offers (rawReplicaPriority os x pick) k) :
    let jobs := actualSixCanonicalJobs hinit label i x a b c t₁ t₂ t₃
    let len : jobs.length = 6 := rfl
    (∀ J ∈ jobs, J.get = fun o => canonicalJobPriority J o.2.val) ∧
    (∀ J ∈ jobs, Function.Injective (fun T : OfferType os => canonicalJobPriority J T.val)) ∧
    (∀ J ∈ jobs, ¬ rawOfferWalkWithin offers (canonicalJobPriority J) k) ∧
    ∀ q : Fin jobs.length, canonicalJobPriority (jobs.get q) =
      rawReplicaPriority os x (sixBracePick label i (Fin.cast len q)) := by
  intro jobs len
  have hG (q : Fin jobs.length) : (jobs.get q).get =
      fun a => rawReplicaPriority os x (sixBracePick label i (Fin.cast len q)) a.2.val := by
    have h := six_brace_jobs_are_exactly_rawReplica (actualPresentation Root g os B hinit)
      label i x a b c t₁ t₂ t₃ (Fin.cast len q)
    have hQ : Fin.cast len.symm (Fin.cast len q) = q := by simp
    change (jobs.get (Fin.cast len.symm (Fin.cast len q))).get =
      (fun a => rawReplicaPriority os x (sixBracePick label i (Fin.cast len q)) a.2.val) at h
    rwa [hQ] at h
  have hRaw (q : Fin jobs.length) := canonicalJobPriority_of_raw (jobs.get q) x _ (hG q)
  refine ⟨?_,?_,?_,hRaw⟩
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [← he,hRaw z]
    exact hG z
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [← he,hRaw z]
    exact rawReplicaPriority_injective_on_offers x hX _
  · intro J hJ
    obtain ⟨q,hq,he⟩ := List.mem_iff_getElem.mp hJ
    let z : Fin jobs.length := ⟨q,hq⟩
    change jobs.get z = J at he
    rw [← he,hRaw z]
    exact hCap _

end
end JSP960.TrueFourCycle


module

public import TrueFourCycleActualAnchorOffers
public import TrueFourCycleMarkedBraceCutoffMass
public import BookJointSurvivalCausal
@[expose] public section

/-! A mixed-horizon signed telescope uses several genuine clock
arrays, but its geometric support is one chronological enrollment.
Each eager read is kept, including reads in an unsuccessful or passive
sweep; their coordinates are not thereby identified across replicas. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

structure MixedJob (O C V : Type*) where
  get : O → V
  root : C
  cutoff : V

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def mixedJobTrace (P : Presentation O C g os) (k : ℕ) (J : MixedJob O C V) :
    List (Action C O) :=
  (timed J.get P.catalog P.next k J.root J.cutoff).1

def mixedTrace (P : Presentation O C g os) (k : ℕ) :
    List (MixedJob O C V) → List (Action C O)
  | [] => []
  | J::Js => mixedJobTrace P k J ++ mixedTrace P k Js

theorem mixedTrace_chronology (P : Presentation O C g os) (k : ℕ)
    (Js : List (MixedJob O C V)) (seen : Finset ℕ)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus) :
    Chronology P seen (mixedTrace P k Js) := by
  induction Js generalizing seen with
  | nil => exact .nil _
  | cons J Js ih =>
    change Chronology P seen (mixedJobTrace P k J ++ mixedTrace P k Js)
    have hE := timed_safe P J.get k J.root J.cutoff seen (hSeen J (by simp))
    apply Chronology.append P hE
    apply ih
    intro Q hq
    exact (hSeen Q (List.mem_cons_of_mem _ hq)).mono (advance_extends P _ _)

theorem mixedTrace_causal (P : Presentation O C g os) (k : ℕ)
    (Js : List (MixedJob O C V)) (s : Ready C O)
    (hRoots : ∀ J ∈ Js, J.root ∈ s.1) :
    Causal P.next s (mixedTrace P k Js) := by
  induction Js generalizing s with
  | nil => exact .nil _
  | cons J Js ih =>
    change Causal P.next s (mixedJobTrace P k J ++ mixedTrace P k Js)
    have hE := timed_causal J.get P.catalog P.next k J.root J.cutoff s (hRoots J (by simp))
    apply hE.append
    apply ih
    intro Q hq
    exact (memory_extends P.next s _).1 (hRoots Q (List.mem_cons_of_mem _ hq))

theorem mixed_job_trace_sublist (P : Presentation O C g os) (k : ℕ)
    (Js : List (MixedJob O C V)) (J : MixedJob O C V) (hJ : J ∈ Js) :
    mixedJobTrace P k J <+ mixedTrace P k Js := by
  induction Js with
  | nil => cases hJ
  | cons A Js ih =>
    change mixedJobTrace P k J <+ mixedJobTrace P k A ++ mixedTrace P k Js
    rcases List.mem_cons.mp hJ with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

/-- In one real marked brace all six chronological scanners are kept
verbatim, with the two left arrays and four hybrid queries assigned
before the geometric processing. The passive worlds are not treated
as independent or deleted from the support. -/
def mixedActualBraceJobs {d : ℕ} {S : Finset Offer} (P : Presentation O C g os)
    (label : Fin d ≃ S) (i : Fin d) (x : RawTwoTape d)
    (a b c : C) (t₁ t₂ t₃ : ℝ) : List (MixedJob O C ℝ) :=
  [⟨queryClock label (hybrid x d) ∘ P.kind,a,t₁⟩,
   ⟨queryClock label (hybrid (pointSwap i x) d) ∘ P.kind,a,t₁⟩,
   ⟨queryClock label (hybrid x (i.val+1)) ∘ P.kind,b,t₂⟩,
   ⟨queryClock label (hybrid x i.val) ∘ P.kind,b,t₂⟩,
   ⟨queryClock label (hybrid x (i.val+1)) ∘ P.kind,c,t₃⟩,
   ⟨queryClock label (hybrid x i.val) ∘ P.kind,c,t₃⟩]

theorem actual_brace_trace_chronological_causal {d : ℕ} {S : Finset Offer}
    (P : Presentation O C g os) (label : Fin d ≃ S) (i : Fin d) (x : RawTwoTape d)
    (a b c : C) (t₁ t₂ t₃ : ℝ) (seen : Finset ℕ) (k : ℕ)
    (ha : coversFocus seen (P.data a).focus) (hb : coversFocus seen (P.data b).focus)
    (hc : coversFocus seen (P.data c).focus) :
    let tr := mixedTrace P k (mixedActualBraceJobs P label i x a b c t₁ t₂ t₃)
    Chronology P seen tr ∧ Causal P.next ({q | q = a ∨ q = b ∨ q = c},∅) tr := by
  dsimp only
  constructor
  · apply mixedTrace_chronology
    intro J hJ
    simp only [mixedActualBraceJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · apply mixedTrace_causal
    intro J hJ
    simp only [mixedActualBraceJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end
end JSP960.TrueFourCycle


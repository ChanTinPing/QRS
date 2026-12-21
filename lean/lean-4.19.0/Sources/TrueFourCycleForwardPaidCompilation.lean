module

public import TrueFourCycleActualForwardAssay
public import TrueFourCycleTrueForwardForest
@[expose] public section

/-! The dated forward birth must enter the physical ledger before
its live-child assays. The synthetic write is only the actual
triangle's enrollment; its two-edge assay is the genuine backward
scanner at that triangle's existing mark. This does not give the
synthetic enrollment an extra clock or an extra live decision. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

structure ForwardPaidJob (O C : Type*) where
  caller : C
  offer : O
  get : O → ℝ

variable {O C : Type*} {g : Graph} {os : List Offer}

def forwardPaidBlock (P : Presentation O C g os) (k : ℕ)
    (J : ForwardPaidJob O C) : List (Action C O) :=
  Action.read J.caller J.offer :: Action.invoke J.caller J.offer ::
    (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1

theorem forward_paid_block_actual_enrollment (P : Presentation O C g os)
    (k : ℕ) (J : ForwardPaidJob O C) (seen : Finset ℕ)
    (hCat : J.offer∈P.catalog J.caller) (hFocus : coversFocus seen (P.data J.caller).focus) :
    Chronology P seen (forwardPaidBlock P k J) ∧
      seen∪faceVerts (P.kind J.offer) ⊆ advance P seen (forwardPaidBlock P k J) := by
  let z := visit P J.caller J.offer
  have hSpec := visit_spec P hCat
  have hBoth : ∀ b,z.pivot b ∈ seen := by
    have h := hFocus _ hSpec.2
    intro b
    cases b
    · exact h.1
    · exact h.2
  have hFace : faceVerts (P.kind J.offer) ⊆ insert z.third seen := by
    rw [←hSpec.1,z.verts]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_insert_of_mem (hBoth false)
    · obtain rfl := Finset.mem_singleton.mp ha
      exact Finset.mem_insert_of_mem (hBoth true)
  have hKnown : coversFocus (insert z.third seen) (P.data (P.next J.offer)).focus := by
    apply PivotVisit.covers_child z seen hBoth
    rw [P.childFocus _ _ hCat,hSpec.1]
    exact Finset.sdiff_subset
  let path := (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1
  constructor
  · exact .next (Or.inl rfl) hCat hFocus
      (.next (Or.inr rfl) hCat hFocus (timed_safe P J.get k _ _ _ hKnown))
  · exact (Finset.union_subset (Finset.subset_insert _ _) hFace).trans
      (advance_extends P (insert z.third seen) path)

def forwardPaidCompilation (P : Presentation O C g os) (k : ℕ)
    (jobs : List (ForwardPaidJob O C)) : List (Action C O) :=
  jobs.flatMap (forwardPaidBlock P k)

def ForwardJobsReady (P : Presentation O C g os) :
    Finset ℕ → List (ForwardPaidJob O C) → Prop
  | _, [] => True
  | seen,J::jobs => J.offer∈P.catalog J.caller ∧ coversFocus seen (P.data J.caller).focus ∧
      ForwardJobsReady P (seen∪faceVerts (P.kind J.offer)) jobs

theorem ForwardJobsReady.mono (P : Presentation O C g os)
    {seen seen' : Finset ℕ} {jobs : List (ForwardPaidJob O C)}
    (h : ForwardJobsReady P seen jobs) (hS : seen⊆seen') :
    ForwardJobsReady P seen' jobs := by
  induction jobs generalizing seen seen' with
  | nil => trivial
  | cons J jobs ih =>
    exact ⟨h.1,h.2.1.mono hS,ih h.2.2 (Finset.union_subset_union_left hS)⟩

theorem forward_paid_compilation_chronology (P : Presentation O C g os)
    (k : ℕ) (seen : Finset ℕ) (jobs : List (ForwardPaidJob O C)) (h : ForwardJobsReady P seen jobs) :
    Chronology P seen (forwardPaidCompilation P k jobs) := by
  induction jobs generalizing seen with
  | nil => exact .nil _
  | cons J jobs ih =>
    have hF := forward_paid_block_actual_enrollment P k J seen h.1 h.2.1
    exact hF.1.append P (ih _ (h.2.2.mono P hF.2))

theorem forward_jobs_ready_from_earlier_face_support
    (P : Presentation O C g os) (seen : Finset ℕ) (seed : Finset Edge)
    (hSeed : coversFocus seen seed) (J : List (ForwardPaidJob O C))
    (hCat : ∀ i : Fin J.length,(J.get i).offer∈P.catalog (J.get i).caller)
    (hPrev : ∀ i : Fin J.length, ∀ e∈(P.data (J.get i).caller).focus,
      e∈seed ∨ ∃ j : Fin J.length, j.val < i.val ∧ e∈faceEdges (P.kind (J.get j).offer)) :
    ForwardJobsReady P seen J := by
  induction J generalizing seen seed with
  | nil => trivial
  | cons H J ih =>
    let R : Finset ℕ := faceVerts (P.kind H.offer)
    let S : Finset Edge := faceEdges (P.kind H.offer)
    have hz : H.offer∈P.catalog H.caller := hCat ⟨0,by simp⟩
    have hd : coversFocus seen (P.data H.caller).focus := by
      intro e he
      rcases hPrev ⟨0,by simp⟩ e he with h|⟨j,hj,_⟩
      · exact hSeed e h
      · exact False.elim (Nat.not_lt_zero _ hj)
    have hC : coversFocus (seen∪R) (seed∪S) := by
      intro e he
      rcases Finset.mem_union.mp he with he|he
      · have h := hSeed e he
        exact ⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2⟩
      · have h := face_edge_endpoints he
        exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩
    refine ⟨hz,hd,ih (seen∪R) (seed∪S) hC ?_ ?_⟩
    · intro i
      exact hCat i.succ
    · intro i e he
      rcases hPrev i.succ e he with h|⟨j,hj,hjE⟩
      · exact Or.inl (Finset.mem_union_left _ h)
      · refine Fin.cases ?_ (fun j hJ hJE => ?_) j hj hjE
        · intro _ h
          exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr ⟨j,(Nat.succ_lt_succ_iff.mp hJ),hJE⟩


end
end JSP960.TrueFourCycle


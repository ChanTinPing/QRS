module

public import TrueFourCycleActualSixBraceWitness
public import TrueFourCycleEffectivePathExpansion
@[expose] public section

/-! The two active changes in a polarized brace carry two actual
descending pivotal paths to the same physical triangle mark. Both
paths occur in the single six-job history: only the two helpers on the
right are switched through the hybrid tape. The third root may remain
passive, and is never asserted independent here. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

def braceScanRoot {d : ℕ} (P : Presentation O C g os)
    (label : Fin d ≃ OfferType os) (k : ℕ) (a : C) (s : ℝ)
    (y : Fin d → ℝ) : ℝ :=
  pathBoolWeight
    (scannerVisits (P.catalog ∘ P.next) (queryClock label y ∘ P.kind) k s (P.catalog a)).2

def BracePairedInJobs (P : Presentation O C g os) (k : ℕ) (T : Offer)
    (Js : List (MixedJob O C ℝ)) (a : C) (s : ℝ) : Prop :=
  ∃ left right : O → ℝ,
    MixedJob.mk left a s ∈ Js ∧ MixedJob.mk right a s ∈ Js ∧
      ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind T k left right s (P.catalog a) path

theorem actual_brace_hybrids_agree_off_pivot {d : ℕ}
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : RawTwoTape d) :
    ∀ T, T ≠ (label i).val →
      queryClock label (hybrid x (i.val+1)) T = queryClock label (hybrid x i.val) T := by
  apply queryClock_only_changed_type label i
  intro j hj
  have hval : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have hlt : (j.val < i.val+1) ↔ j.val < i.val := by omega
  simp only [hybrid,hlt]

private theorem brace_hybrid_pair_paths {d : ℕ} (P : Presentation O C g os)
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : RawTwoTape d)
    (k : ℕ) (a : C) (s : ℝ) (Js : List (MixedJob O C ℝ))
    (hL : MixedJob.mk (queryClock label (hybrid x (i.val+1)) ∘ P.kind) a s ∈ Js)
    (hR : MixedJob.mk (queryClock label (hybrid x i.val) ∘ P.kind) a s ∈ Js)
    (h : pivotDiff i (braceScanRoot P label k a s) x ≠ 0) :
    BracePairedInJobs P k (label i).val Js a s := by
  let left := queryClock label (hybrid x (i.val+1)) ∘ P.kind
  let right := queryClock label (hybrid x i.val) ∘ P.kind
  have hAg (o : O) (ho : P.kind o ≠ (label i).val) : left o = right o :=
    actual_brace_hybrids_agree_off_pivot label i x (P.kind o) ho
  change pathBoolWeight (scannerVisits (P.catalog ∘ P.next) left k s (P.catalog a)).2 -
    pathBoolWeight (scannerVisits (P.catalog ∘ P.next) right k s (P.catalog a)).2 ≠ 0 at h
  cases h₁ : (scannerVisits (P.catalog ∘ P.next) left k s (P.catalog a)).2 <;>
    cases h₂ : (scannerVisits (P.catalog ∘ P.next) right k s (P.catalog a)).2
  · exact (h (by rw [h₁,h₂,sub_self])).elim
  · exact ⟨right,left,hR,hL,paired_pivot_path_of_signed_difference _ P.kind
      (label i).val k right left (fun o ho => (hAg o ho).symm) s (P.catalog a) h₂ h₁⟩
  · exact ⟨left,right,hL,hR,paired_pivot_path_of_signed_difference _ P.kind
      (label i).val k left right hAg s (P.catalog a) h₁ h₂⟩
  · exact (h (by rw [h₁,h₂,sub_self])).elim

theorem actual_six_brace_nonzero_two_active_paths {d : ℕ} (P : Presentation O C g os)
    (label : Fin d ≃ OfferType os) (i : Fin d) (X : OfferType os × Fin 2 → ℝ)
    (k : ℕ) (a b c : C) (s t u : ℝ)
    (h : activePassiveBrace i (braceScanRoot P label k a s)
      (braceScanRoot P label k b t) (braceScanRoot P label k c u) (braceTape label X) ≠ 0) :
    let x := braceTape label X
    let Js := mixedActualBraceJobs P label i x a b c s t u
    BracePairedInJobs P k (label i).val Js a s ∧
      (BracePairedInJobs P k (label i).val Js b t ∨
        BracePairedInJobs P k (label i).val Js c u) := by
  intro x Js
  unfold activePassiveBrace at h
  have hA : leftDiff i (braceScanRoot P label k a s) x ≠ 0 :=
    fun h0 => h (by rw [show braceTape label X = x from rfl,h0,zero_mul])
  have hBoth : pivotDiff i (braceScanRoot P label k b t) x ≠ 0 ∨
      pivotDiff i (braceScanRoot P label k c u) x ≠ 0 := by
    by_contra! hn
    apply h
    rw [show braceTape label X = x from rfl,hn.1,hn.2,zero_mul,mul_zero,add_zero,mul_zero]
  constructor
  · apply actual_six_brace_nonzero_has_pivotal_path P label i X a b c s t u k
    intro hEq
    apply hA
    simp only [leftDiff,braceScanRoot,x,hEq,sub_self]
  · rcases hBoth with hb|hc
    · apply Or.inl
      apply brace_hybrid_pair_paths P label i x k b t Js _ _ hb <;>
        simp [Js,mixedActualBraceJobs]
    · apply Or.inr
      apply brace_hybrid_pair_paths P label i x k c u Js _ _ hc <;>
        simp [Js,mixedActualBraceJobs]

/-- An independent passive factor times the covariance of b,c does
not require a third active trace. Its two active calls use the same
two-array recipe by repeating the root c as the passive slot. -/
theorem repeat_boolean_passive_brace {d : ℕ} (i : Fin d)
    (F G : (Fin d → ℝ) → ℝ) (x : RawTwoTape d)
    (hG : ∀ y, G y*G y = G y) :
    activePassiveBrace i F G G x = leftDiff i F x * pivotDiff i G x := by
  unfold activePassiveBrace
  rw [← pivotDiff_product]
  congr 1
  exact congrArg (fun K => pivotDiff i K x) (funext hG)

end
end JSP960.TrueFourCycle

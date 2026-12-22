module

public import TrueFourCycleSameMOrdinaryStoppedRank
@[expose] public section

/-! Source-only. Start the ordinary C4 drift at a real intermediate
accepted index by zero padding its increments, not by replacing the
conditional law at that index. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open scoped Classical BigOperators
noncomputable section

/-- Host after a prescribed number of recorded accepted steps, clamped
if the supplied finite transcript contains fewer slots. -/
def ordinaryTraceHostAt : {k : ℕ} → ℕ → (G : Graph) → PrefixTrace k → Graph
  | 0, _, G, _ => G
  | _+1, 0, G, _ => G
  | _+1, j+1, G, w => ordinaryTraceHostAt j (advance G w.1) w.2

theorem ordinary_trace_host_zero (k : ℕ) (G : Graph) (w : PrefixTrace k) :
    ordinaryTraceHostAt 0 G w=G := by cases k <;> rfl

theorem ordinary_trace_hostAt_accepted (H j : ℕ) (hj : j≤H) (G : Graph) (xs : List Offer) :
    ordinaryTraceHostAt j G (acceptedTrace H xs)=host G (acceptedTrace j xs) := by
  induction H generalizing j G xs with
  | zero =>
    have h : j=0 := by omega
    subst j
    rfl
  | succ H ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases xs with
      | nil =>
        exact ih j (by omega) G []
      | cons u xs =>
        exact ih j (by omega) (removeOffer G u) xs

def ordinaryWindowJump (A : ℕ) (J : Graph→ℝ) (i : ℕ) (G : Graph) (u : Offer) : ℝ :=
  if A ≤ i then J (removeOffer G u)-J G else 0

theorem ordinary_window_trace_telescopes (T : Finset Offer) (active : ℕ→Graph→Prop)
    (A : ℕ) (J : Graph→ℝ) (k i : ℕ) (G : Graph) (w : PrefixTrace k) (z : ℝ)
    (hw : traceGood (fun l S=>active l S ∧ (liveProposals T S).Nonempty) i G w) :
    ordinaryStoppedScalar T active (ordinaryWindowJump A J) i G z w =
      z+J (host G w)-J (ordinaryTraceHostAt (A-i) G w) := by
  induction k generalizing i G z with
  | zero => simp [ordinaryStoppedScalar,host,ordinaryTraceHostAt]
  | succ k ih =>
    obtain ⟨u,w⟩ := w
    cases u with
    | none => simp [traceGood] at hw
    | some u =>
      have hh : (active i G ∧ (liveProposals T G).Nonempty) ∧
          traceGood (fun l S=>active l S ∧ (liveProposals T S).Nonempty) (i+1) (removeOffer G u) w := by
        simpa [traceGood,advance] using hw
      simp only [ordinaryStoppedScalar,ite_eq_left hh.1,host,advance]
      have hTail := ih (i+1) (removeOffer G u) w (z+ordinaryWindowJump A J i G u) hh.2
      rw [hTail]
      by_cases h : A ≤ i
      · have h₁ : A-i=0 := Nat.sub_eq_zero_of_le h
        have h₂ : A-(i+1)=0 := Nat.sub_eq_zero_of_le (by omega)
        simp only [h₁,h₂,ordinary_trace_host_zero,ordinaryWindowJump,ite_eq_left h]
        change _ = z+J (host (removeOffer G u) w)-J G
        ring
      · have h₁ : A-i=(A-(i+1))+1 := by omega
        rw [h₁]
        simp only [ordinaryTraceHostAt,advance,ordinaryWindowJump,ite_eq_right h,add_zero]

/-- General pointwise debit ledger on the same physical transcript. -/
theorem ordinary_trace_negative_drift_to_raw (T : Finset Offer) (active : ℕ→Graph→Prop)
    (f : ℕ→Graph→Offer→ℝ) (c : ℕ→Graph→ℝ)
    (hC : ∀ i G,active i G → (liveProposals T G).Nonempty → -c i G≤ordinaryLiveMean T f i G)
    (k i : ℕ) (G : Graph) (w : PrefixTrace k) (m b z : ℝ)
    (hw : traceGood (fun l S=>active l S ∧ (liveProposals T S).Nonempty) i G w) :
    ordinaryStoppedScalar T active (fun l S u=>f l S u-ordinaryLiveMean T f l S) i G m w-
      ordinaryStoppedScalar T active (fun l S _=>c l S) i G b w ≤
      ordinaryStoppedScalar T active f i G z w + m-b-z := by
  induction k generalizing i G m b z with
  | zero => simp only [ordinaryStoppedScalar]; linarith
  | succ k ih =>
    obtain ⟨u,w⟩ := w
    cases u with
    | none => simp [traceGood] at hw
    | some u =>
      have hh : (active i G ∧ (liveProposals T G).Nonempty) ∧
          traceGood (fun l S=>active l S ∧ (liveProposals T S).Nonempty)
            (i+1) (removeOffer G u) w := by
        simpa [traceGood,advance] using hw
      simp only [ordinaryStoppedScalar,ite_eq_left hh.1]
      have H := ih (i+1) (removeOffer G u) w
        (m+(f i G u-ordinaryLiveMean T f i G)) (b+c i G) (z+f i G u) hh.2
      linarith only [H,hC i G hh.1.1 hh.1.2]

#print axioms ordinary_trace_hostAt_accepted
#print axioms ordinary_window_trace_telescopes
#print axioms ordinary_trace_negative_drift_to_raw
end
end JSP960.TrueFourCycle

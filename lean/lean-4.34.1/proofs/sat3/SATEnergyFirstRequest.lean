module

public import SATEnergyMicroClock
@[expose] public section

/-!
# Earliest-request clocks: adding a testing-clause request

This is the deterministic part of the synchronous microbatch argument. A
full view uses the same fallback bit and the same tie bit as its cavity
view. The single added testing clause can only add requests satisfying its
own literal, read from the actual directed-view clocks of its other ports.
This module does not identify finite graph neighborhoods with the BP tree.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Finset

abbrev BinaryRequests := ℕ → Bool → Prop

def HasRequest (req : BinaryRequests) (r : ℕ) : Prop := req r false ∨ req r true

def firstClock (L : ℕ) (req : BinaryRequests) : ℕ :=
  if h : ∃ r, r < L ∧ HasRequest req r then Nat.find h else L

theorem firstClock_le (L : ℕ) (req : BinaryRequests) : firstClock L req ≤ L := by
  unfold firstClock
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · rfl

theorem firstClock_le_round {L : ℕ} {req : BinaryRequests} {r : ℕ}
    (hr : r < L) (hreq : HasRequest req r) : firstClock L req ≤ r := by
  have h : ∃ s, s < L ∧ HasRequest req s := ⟨r,hr,hreq⟩
  rw [firstClock,dite_eq_left h]
  exact Nat.find_min' h ⟨hr,hreq⟩

theorem firstClock_requests {L : ℕ} {req : BinaryRequests} (h : firstClock L req < L) :
    HasRequest req (firstClock L req) := by
  unfold firstClock at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2
  · exact (lt_irrefl L h).elim

theorem before_firstClock {L : ℕ} {req : BinaryRequests} {r : ℕ}
    (h : r < firstClock L req) (b : Bool) : ¬ req r b := by
  intro hr
  have hh : HasRequest req r := by cases b <;> simp [HasRequest,hr]
  exact (not_le_of_gt h) (firstClock_le_round (h.trans_le (firstClock_le L req)) hh)

def chooseRequested (req : BinaryRequests) (tie : ℕ → Bool) (r : ℕ) : Bool :=
  if req r true then if req r false then tie r else true else false

def clockBit (L : ℕ) (req : BinaryRequests) (tie : ℕ → Bool) (fallback : Bool) : Bool :=
  if firstClock L req < L then chooseRequested req tie (firstClock L req) else fallback

/-- Testing clauses add only satisfying requests. In the sign convention
of this local literal that value is true. -/
def addTrueRequests (req : BinaryRequests) (extra : ℕ → Prop) : BinaryRequests :=
  fun r b => req r b ∨ b = true ∧ extra r

theorem firstClock_addTrue_le (L : ℕ) (req : BinaryRequests) (extra : ℕ → Prop) :
    firstClock L (addTrueRequests req extra) ≤ firstClock L req := by
  by_cases h : firstClock L req < L
  · apply firstClock_le_round h
    rcases firstClock_requests h with hf | ht
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inl ht)
  · exact (firstClock_le L _).trans (le_of_not_gt h)

theorem clockBit_addTrue_early {L : ℕ} {req : BinaryRequests} {extra : ℕ → Prop}
    (tie : ℕ → Bool) (fallback : Bool)
    (h : firstClock L (addTrueRequests req extra) < firstClock L req) :
    clockBit L (addTrueRequests req extra) tie fallback = true := by
  have hL := h.trans_le (firstClock_le L req)
  have hf : ¬ addTrueRequests req extra (firstClock L (addTrueRequests req extra)) false := by
    have hh := before_firstClock h false
    simp [addTrueRequests,hh]
  have ht : addTrueRequests req extra (firstClock L (addTrueRequests req extra)) true :=
    (firstClock_requests hL).resolve_left hf
  simp [clockBit,chooseRequested,hL,ht,hf]

theorem clockBit_addTrue_preserves {L : ℕ} {req : BinaryRequests} (extra : ℕ → Prop)
    (tie : ℕ → Bool) (fallback : Bool) (h : clockBit L req tie fallback = true) :
    clockBit L (addTrueRequests req extra) tie fallback = true := by
  rcases lt_or_eq_of_le (firstClock_addTrue_le L req extra) with hl | he
  · exact clockBit_addTrue_early tie fallback hl
  · by_cases hL : firstClock L req < L
    · simp only [clockBit,hL,ite_true] at h
      rw [clockBit,he,ite_eq_left hL]
      have ht : req (firstClock L req) true := by
        by_contra hn
        simp [chooseRequested,hn] at h
      have hnew : addTrueRequests req extra (firstClock L req) true := Or.inl ht
      simpa [chooseRequested,addTrueRequests,ht] using h
    · simpa [clockBit,he,hL] using h

theorem clockBit_addTrue_before {L : ℕ} {req : BinaryRequests} {extra : ℕ → Prop}
    (tie : ℕ → Bool) (fallback : Bool) {r : ℕ}
    (hr : r < firstClock L req) (hx : extra r) :
    clockBit L (addTrueRequests req extra) tie fallback = true := by
  have he : HasRequest (addTrueRequests req extra) r := Or.inr (Or.inr ⟨rfl,hx⟩)
  exact clockBit_addTrue_early tie fallback
    ((firstClock_le_round (hr.trans_le (firstClock_le L req)) he).trans_lt hr)

variable (s : Finset (Fin 3)) (L : ℕ) (req : Fin 3 → BinaryRequests)
  (tie : Fin 3 → ℕ → Bool) (fallback : Fin 3 → Bool)

def cavityClocks (j : Fin 3) : ℕ := firstClock L (req j)

def cavityBits (j : Fin 3) : Bool := clockBit L (req j) (tie j) (fallback j)

def cavityAsksFalse (j : Fin 3) : Bool :=
  decide (req j (cavityClocks L req j) false)

/-- One actual testing clause: just one other port is unset and sends a
falsifying request. The remaining soft ports were assigned false sooner.
Hard-false ports can be removed from s; no hard-true port is used here. -/
def testClauseExtra (j : Fin 3) (r : ℕ) : Prop :=
  ∃ i ∈ s, i ≠ j ∧ cavityClocks L req i = r ∧ req i r false ∧
    ∀ k ∈ s, k ≠ i → k ≠ j → cavityClocks L req k < r ∧ cavityBits L req tie fallback k = false

def fullSideBit (j : Fin 3) : Bool :=
  clockBit L (addTrueRequests (req j) (testClauseExtra s L req tie fallback j))
    (tie j) (fallback j)

theorem filledBit_implies_fullSideBit (j : Fin 3)
    (hf : filledBit s (cavityClocks L req) (cavityBits L req tie fallback)
      (cavityAsksFalse L req) j = true) :
    fullSideBit s L req tie fallback j = true := by
  unfold filledBit at hf
  split_ifs at hf with hRes
  · obtain ⟨i,hi,ht,hasks,hbefore⟩ := hRes
    have hne : i ≠ j := fun e => by simp [e] at ht
    have hs : testClauseExtra s L req tie fallback j (cavityClocks L req i) :=
      ⟨i,hi,hne,rfl,of_decide_eq_true hasks,hbefore⟩
    exact clockBit_addTrue_before _ _ ht hs
  · exact clockBit_addTrue_preserves _ _ _ hf

/-- Distinct clocks and at least two soft ports imply one satisfying full
bit. A false finite-time cavity adopter must request false; the possible
never-adopted port is used only as a target, never as a helper. -/
theorem shared_clock_clause (hsize : 2 ≤ s.card)
    (hu : Set.InjOn (cavityClocks L req) (s : Set (Fin 3))) :
    ∃ j ∈ s, fullSideBit s L req tie fallback j = true := by
  apply clock_satisfied s hsize (cavityClocks L req) (cavityBits L req tie fallback)
    (fullSideBit s L req tie fallback) hu
  · intro i _ hlater
    obtain ⟨j,hj,hlt⟩ := hlater
    have hn : ¬ ∃ r ≤ cavityClocks L req i, testClauseExtra s L req tie fallback i r := by
      rintro ⟨r,hr,k,hk,hne,hkr,_,hbefore⟩
      have hjk : j ≠ k := fun e => (not_le_of_gt hlt) (e ▸ (hkr.trans_le hr))
      have hji : j ≠ i := fun e => by simp [e] at hlt
      exact (not_le_of_gt hlt) ((hbefore j hj hjk hji).1.le.trans hr)
    have he : firstClock L
        (addTrueRequests (req i) (testClauseExtra s L req tie fallback i)) =
          firstClock L (req i) := by
      refine le_antisymm (firstClock_addTrue_le _ _ _) (le_of_not_gt fun hl => ?_)
      have hL := hl.trans_le (firstClock_le L (req i))
      have hh := firstClock_requests hL
      rcases hh with hf | ht
      · have hz := before_firstClock hl false
        exact hz (by simpa [addTrueRequests] using hf)
      · rcases ht with hOld | ⟨_,hExtra⟩
        · exact before_firstClock hl true hOld
        · exact hn ⟨_,hl.le,hExtra⟩
    unfold fullSideBit cavityBits clockBit
    rw [he]
    by_cases hL : firstClock L (req i) < L
    · have hz : ¬ testClauseExtra s L req tie fallback i (firstClock L (req i)) :=
        fun h => hn ⟨_,le_rfl,h⟩
      simp [hL,chooseRequested,addTrueRequests,hz]
    · simp [hL]
  · intro i hi j hj hij hmax hfalse
    have hne : i ≠ j := fun e => by simp [e] at hij
    have hfinite : cavityClocks L req i < L :=
      hij.trans_le (firstClock_le L (req j))
    have hf : req i (cavityClocks L req i) false := by
      have hh := firstClock_requests hfinite
      rcases hh with hf | ht
      · exact hf
      · by_contra hnf
        have hz := hfalse i hi hne
        change (if firstClock L (req i) < L
          then chooseRequested (req i) (tie i) (firstClock L (req i))
          else fallback i) = false at hz
        change firstClock L (req i) < L at hfinite
        change ¬ req i (firstClock L (req i)) false at hnf
        simp [hfinite,chooseRequested,ht,hnf] at hz
    have hExtra : testClauseExtra s L req tie fallback j (cavityClocks L req i) := by
      refine ⟨i,hi,hne,rfl,hf,?_⟩
      intro k hk hki hkj
      exact ⟨lt_of_le_of_ne (hmax k hk hkj) (fun e => hki (hu hk hi e)),hfalse k hk hkj⟩
    exact clockBit_addTrue_before _ _ hij hExtra

#print axioms firstClock_requests
#print axioms clockBit_addTrue_before
#print axioms clockBit_addTrue_preserves
#print axioms filledBit_implies_fullSideBit
#print axioms shared_clock_clause
end Response.SATModel.EnergyBridge

module

public import SATEnergyOpenClock
public import SATEnergyFirstRequest
@[expose] public section

/-!
# A single physical assignment from the same cavity/full schedule

Clock calculations are literal-oriented, whereas a physical variable has
one bit shared by every incidence. The sign change commutes with earliest
adoption, including ties and never-adopted variables. On a clause with
distinct names, its addition contributes exactly one positive request in
the frame of any one of its ports. The outgoing schedule is explicit; its
realization by the least-closure microbatch recurrence is not assumed by a
generic graph model or hidden in a marginal independence assertion.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset

def frameBit (sign b : Bool) : Bool := if sign then b else !b

def frameRequests (sign : Bool) (req : BinaryRequests) : BinaryRequests :=
  fun r b => req r (frameBit sign b)

theorem frameBit_eq_true (sign b : Bool) : frameBit sign b = true ↔ b = sign := by
  cases sign <;> cases b <;> decide

theorem hasRequest_frame (sign : Bool) (req : BinaryRequests) (r : ℕ) :
    HasRequest (frameRequests sign req) r = HasRequest req r := by
  cases sign <;> simp [HasRequest,frameRequests,frameBit,or_comm]

theorem firstClock_frame (L : ℕ) (sign : Bool) (req : BinaryRequests) :
    firstClock L (frameRequests sign req) = firstClock L req := by
  simp only [firstClock,hasRequest_frame]

theorem chooseRequested_frame (sign : Bool) (req : BinaryRequests) (tie : ℕ → Bool)
    (r : ℕ) (hr : HasRequest req r) :
    chooseRequested (frameRequests sign req) (fun k => frameBit sign (tie k)) r =
      frameBit sign (chooseRequested req tie r) := by
  cases sign <;> by_cases hf : req r false <;> by_cases ht : req r true <;>
    simp [HasRequest,hf,ht] at hr <;>
    simp [chooseRequested,frameRequests,frameBit,hf,ht]

theorem clockBit_frame (L : ℕ) (sign : Bool) (req : BinaryRequests)
    (tie : ℕ → Bool) (fallback : Bool) :
    clockBit L (frameRequests sign req) (fun k => frameBit sign (tie k)) (frameBit sign fallback) =
      frameBit sign (clockBit L req tie fallback) := by
  unfold clockBit
  rw [firstClock_frame]
  by_cases hr : firstClock L req < L
  · simp only [hr,ite_true]
    exact chooseRequested_frame sign req tie _ (firstClock_requests hr)
  · simp only [hr,ite_false]

variable {n m : ℕ}

abbrev OutgoingClock (m : ℕ) := Fin m → Fin 3 → ℕ → Prop

def variableRequests (F : Formula n m) (self : Fin n → BinaryRequests)
    (emit : OutgoingClock m) (omitted : Option (Fin m)) (x : Fin n) : BinaryRequests :=
  fun r b => self x r b ∨
    ∃ i j, omitted ≠ some i ∧ (F i j).1 = x ∧ (F i j).2 = b ∧ emit i j r

def clauseCavity (F : Formula n m) (self : Fin n → BinaryRequests)
    (emit : OutgoingClock m) (i : Fin m) (j : Fin 3) : BinaryRequests :=
  frameRequests (F i j).2 (variableRequests F self emit (some i) (F i j).1)

def clauseTie (F : Formula n m) (tie : Fin n → ℕ → Bool)
    (i : Fin m) (j : Fin 3) (r : ℕ) : Bool :=
  frameBit (F i j).2 (tie (F i j).1 r)

def clauseFallback (F : Formula n m) (fallback : Assignment n) (i : Fin m) (j : Fin 3) : Bool :=
  frameBit (F i j).2 (fallback (F i j).1)

theorem variableRequests_restore (F : Formula n m) (self : Fin n → BinaryRequests)
    (emit : OutgoingClock m) (i : Fin m) (j : Fin 3)
    (huniq : Function.Injective (fun j => (F i j).1)) :
    frameRequests (F i j).2 (variableRequests F self emit none (F i j).1) =
      addTrueRequests (clauseCavity F self emit i j) (emit i j) := by
  funext r b
  apply propext
  have hb : (F i j).2 = frameBit (F i j).2 b ↔ b = true := by
    cases h : (F i j).2 <;> cases b <;> decide
  constructor
  · rintro (own | ⟨u,k,_,hx,hs,he⟩)
    · exact Or.inl (Or.inl own)
    · by_cases hu : u = i
      · subst u
        have hk : k = j := huniq hx
        subst k
        exact Or.inr ⟨hb.mp hs,he⟩
      · exact Or.inl (Or.inr ⟨u,k,(fun h => hu (Option.some.inj h).symm),hx,hs,he⟩)
  · rintro ((own | ⟨u,k,_,hx,hs,he⟩) | ⟨btrue,he⟩)
    · exact Or.inl own
    · exact Or.inr ⟨u,k,by simp,hx,hs,he⟩
    · exact Or.inr ⟨i,j,by simp,rfl,hb.mpr btrue,he⟩

def physicalClockAssignment {F : Formula n m} (C : HardCover F) (L : ℕ)
    (self : Fin n → BinaryRequests) (emit : OutgoingClock m)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) : Assignment n :=
  fun x => match C.mark x with
    | some b => b
    | none => clockBit L (variableRequests F self emit none x) (tie x) (fallback x)

theorem physicalClockAssignment_respects {F : Formula n m} (C : HardCover F) (L : ℕ)
    (self : Fin n → BinaryRequests) (emit : OutgoingClock m)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) :
    C.Respects (physicalClockAssignment C L self emit tie fallback) := by
  intro x b h
  simp [physicalClockAssignment,h]

theorem physicalClockAssignment_side {F : Formula n m}
    (C : HardCover F) (L : ℕ) (self : Fin n → BinaryRequests) (emit : OutgoingClock m)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n)
    (i : Fin m) (j : Fin 3) (hj : j ∈ C.Soft i)
    (huniq : Function.Injective (fun j => (F i j).1))
    (hclause : emit i j = testClauseExtra (C.Soft i) L
      (clauseCavity F self emit i) (clauseTie F tie i) (clauseFallback F fallback i) j) :
    (physicalClockAssignment C L self emit tie fallback (F i j).1 = (F i j).2) ↔
    (fullSideBit (C.Soft i) L (clauseCavity F self emit i) (clauseTie F tie i)
      (clauseFallback F fallback i) j = true) := by
  have hm := (Finset.mem_filter.mp hj).2
  rw [physicalClockAssignment,hm]
  rw [← frameBit_eq_true]
  rw [← clockBit_frame, variableRequests_restore F self emit _ _ huniq, hclause]
  rfl

/-- With one shared variable assignment and real cavity-derived testing
requests, the only costs are illegal clauses and simultaneous soft endpoint
clocks. Repeated-variable clauses can be put in the first category. -/
theorem physicalClockAssignment_violations {F : Formula n m}
    (C : HardCover F) (L : ℕ) (self : Fin n → BinaryRequests) (emit : OutgoingClock m)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) (bad : Finset (Fin m))
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (huniq : ∀ i, i ∉ bad → Function.Injective (fun j => (F i j).1))
    (hclause : ∀ i, i ∉ bad → C.NoHardTrue i → ∀ j ∈ C.Soft i,
      emit i j = testClauseExtra (C.Soft i) L (clauseCavity F self emit i)
        (clauseTie F tie i) (clauseFallback F fallback i) j) :
    violations F (physicalClockAssignment C L self emit tie fallback) ≤
      bad.card + ∑ i : Fin m, (tiePairs (C.Soft i)
          (cavityClocks L (clauseCavity F self emit i))).card := by
  let P (i : Fin m) := tiePairs (C.Soft i) (cavityClocks L (clauseCavity F self emit i))
  let ties : Finset (Fin m) := Finset.univ.filter (fun i => (P i).Nonempty)
  let σ := physicalClockAssignment C L self emit tie fallback
  have hs := physicalClockAssignment_respects C L self emit tie fallback
  have hsub : Finset.univ.filter (fun i : Fin m =>
      ∀ j : Fin 3, σ (F i j).1 ≠ (F i j).2) ⊆ bad ∪ ties := by
    intro i hi
    by_cases hb : i ∈ bad
    · exact Finset.mem_union_left _ hb
    by_cases ht : i ∈ ties
    · exact Finset.mem_union_right _ ht
    exfalso
    have hver := (Finset.mem_filter.mp hi).2
    have hn : C.NoHardTrue i := fun j hj => hver j (hs _ _ hj)
    have hnot : ¬ (P i).Nonempty := fun x => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x⟩)
    obtain ⟨j,hj,htrue⟩ := shared_clock_clause (C.Soft i) L (clauseCavity F self emit i)
      (clauseTie F tie i) (clauseFallback F fallback i) (C.two_soft (hgood i hb) hn)
      (no_tie_injOn _ _ hnot)
    exact hver j ((physicalClockAssignment_side C L self emit tie fallback i j hj
      (huniq i hb) (hclause i hb hn j hj)).mpr htrue)
  have hsum : ties.card ≤ ∑ i : Fin m, (P i).card := by
    rw [show ties = _ from rfl, Finset.card_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with he
    · exact Finset.one_le_card.mpr he
    · exact Nat.zero_le _
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left hsum _)

#print axioms clockBit_frame
#print axioms variableRequests_restore
#print axioms physicalClockAssignment_side
#print axioms physicalClockAssignment_violations
end Response.SATModel.EnergyBridge

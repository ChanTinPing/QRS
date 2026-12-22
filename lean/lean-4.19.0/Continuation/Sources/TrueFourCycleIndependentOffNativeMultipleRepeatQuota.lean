module

public import TrueFourCycleIndependentOffNativeMultipleRepeatActualOrder
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Sequential duplicate count relative to the paid set. Changing
the order of the continuation does not change this count. -/
def offNativeRepeatDebt (V : Finset ℕ) (xs : List ℕ) : ℕ :=
  xs.length + V.card - (V ∪ xs.toFinset).card

private theorem off_native_repeat_debt_cons (V : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    offNativeRepeatDebt V (x::xs) =
      (if x∈V then 1 else 0) + offNativeRepeatDebt (insert x V) xs := by
  classical
  have hU : V ∪ (x::xs).toFinset = insert x V ∪ xs.toFinset := by
    ext j
    simp
  have hCap : (insert x V ∪ xs.toFinset).card ≤ (insert x V).card + xs.length :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le xs) _)
  unfold offNativeRepeatDebt
  rw [hU,List.length_cons]
  by_cases hx : x∈V
  · rw [ite_eq_left hx,Finset.insert_eq_of_mem hx] at *
    omega
  · rw [ite_eq_right hx]
    rw [Finset.card_insert_of_notMem hx] at *
    omega

/-- Select exactly the requested number of repeat slots after the
paid prefix, evaluating each test against already filled labels.
An unselected repeat remains legal in an unrestricted fresh slot.
This selects a schedule from an already observed word, not a
condition on an unrevealed random coordinate. -/
theorem off_native_repeat_completion_quota
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J : ℕ)
    (A xs : List ℕ) (r : ℕ)
    (hr : r ≤ offNativeRepeatDebt (V ∪ A.toFinset) xs)
    (hLive : ∀ i (hi : i<xs.length),
      xs[i]'hi ∈ degreeGateHostBirthOptions T (P (A++xs.take i)).1 (P (A++xs.take i)).2)
    (hLength : A.length+xs.length≤J) :
    ∃ Q : List DegreeGateCompletionSlot,
      Q.count .repeated=r ∧ Q.count .fresh+r=xs.length ∧
      A++xs∈degreeGateCompletionWords (offNativeDynamicRepeatNext T P V J) Q A := by
  classical
  induction xs generalizing A r with
  | nil =>
    have h0 : r=0 := by simpa [offNativeRepeatDebt] using hr
    subst r
    exact ⟨[],by simp,by simp,by simp [degreeGateCompletionWords]⟩
  | cons x xs ih =>
    let B := V ∪ A.toFinset
    let z := if x∈B ∧ 0<r then 1 else 0
    let slot : DegreeGateCompletionSlot := if z=1 then .repeated else .fresh
    have hSet : V ∪ (A++[x]).toFinset = insert x B := by
      ext j
      simp [B,List.toFinset_append]
    have hZ : z≤r := by
      unfold z
      split <;> omega
    have hTail : r-z ≤ offNativeRepeatDebt (V ∪ (A++[x]).toFinset) xs := by
      change r ≤ offNativeRepeatDebt B (x::xs) at hr
      rw [off_native_repeat_debt_cons] at hr
      rw [hSet]
      by_cases hx : x∈B
      · rw [ite_eq_left hx] at hr
        by_cases h0 : 0<r
        · have hz : z=1 := ite_eq_left ⟨hx,h0⟩
          rw [hz]
          omega
        · omega
      · rw [ite_eq_right hx] at hr
        exact (Nat.sub_le _ _).trans (by simpa using hr)
    have hS : A.length≤J := by simp only [List.length_cons] at hLength; omega
    have hBirth : x∈degreeGateHostBirthOptions T (P A).1 (P A).2 := by
      have hh := hLive 0 (by simp)
      simp only [List.getElem_cons_zero,List.take_zero,List.append_nil] at hh
      exact hh
    obtain ⟨Q,hQR,hQF,hQ⟩ := ih (A++[x]) (r-z) hTail
      (by
        intro i hi
        have hh := hLive (i+1) (by simpa using hi)
        simp only [List.take_succ_cons,List.getElem_cons_succ] at hh
        rw [List.append_assoc,List.singleton_append]
        exact hh)
      (by simp at hLength ⊢; omega)
    have hHead : x∈offNativeDynamicRepeatNext T P V J A slot := by
      unfold offNativeDynamicRepeatNext
      rw [ite_eq_left hS]
      by_cases hz : z=1
      · have hx : x∈B := by
          by_contra hn
          simp [z,hn] at hz
        have hx' : x∈V ∪ A.toFinset := hx
        simpa [slot,hz,hBirth] using hx'
      · simp [slot,hz,hBirth]
    refine ⟨slot::Q,?_,?_,?_⟩
    · have hzCases : z=0 ∨ z=1 := by unfold z; split <;> simp
      rcases hzCases with hz|hz <;> simp [slot,hz] at hQR ⊢ <;> omega
    · have hzCases : z=0 ∨ z=1 := by unfold z; split <;> simp
      rcases hzCases with hz|hz <;> simp [slot,hz] at hQF ⊢ <;> omega
    · refine Finset.mem_biUnion.mpr ⟨x,hHead,?_⟩
      simpa only [List.append_assoc,List.singleton_append] using hQ

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

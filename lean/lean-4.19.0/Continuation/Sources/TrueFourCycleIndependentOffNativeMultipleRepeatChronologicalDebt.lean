module

public import TrueFourCycleIndependentOffNativeMultipleRepeatQuota
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- After moving the first paid repeat before the unfilled suffix,
subtract the repeat count of the actual paid portion, not the
number of original indices moved. Supports can be compared by
their actual painted image, regardless of arm interleaving. -/
theorem off_native_repeat_debt_append (V : Finset ℕ) (A xs : List ℕ) :
    offNativeRepeatDebt V (A++xs) =
      offNativeRepeatDebt V A + offNativeRepeatDebt (V∪A.toFinset) xs := by
  classical
  have hA : (V∪A.toFinset).card≤A.length+V.card := by
    exact (Finset.card_union_le _ _).trans (by
      have h : A.toFinset.card≤A.length := List.toFinset_card_le A
      omega)
  have hX : ((V∪A.toFinset)∪xs.toFinset).card≤xs.length+(V∪A.toFinset).card := by
    exact (Finset.card_union_le _ _).trans (by
      have h : xs.toFinset.card≤xs.length := List.toFinset_card_le xs
      omega)
  unfold offNativeRepeatDebt
  rw [List.length_append,List.toFinset_append,←Finset.union_assoc]
  omega

theorem off_native_paid_one_repeat_leaves_quota (V : Finset ℕ) (A xs : List ℕ)
    (r : ℕ) (hPaid : offNativeRepeatDebt V A=1)
    (hWhole : r+1 ≤ offNativeRepeatDebt V (A++xs)) :
    r ≤ offNativeRepeatDebt (V∪A.toFinset) xs := by
  rw [off_native_repeat_debt_append,hPaid] at hWhole
  omega

/-- Before the paid repeat the actual labels and the root positions
are injective, so its single appended label contributes exactly one.
The only input about the continuation is the full painted defect. -/
theorem off_native_first_paid_repeat_then_completion
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J : ℕ)
    (A : List ℕ) (x : ℕ) (xs : List ℕ) (r : ℕ)
    (hPre : (V∪A.toFinset).card=A.length+V.card)
    (hx : x∈V∪A.toFinset)
    (hWhole : r+1 ≤ offNativeRepeatDebt V ((A++[x])++xs))
    (hLive : ∀ i (hi : i<xs.length), xs[i]'hi ∈
      degreeGateHostBirthOptions T (P ((A++[x])++xs.take i)).1 (P ((A++[x])++xs.take i)).2)
    (hLength : (A++[x]).length+xs.length≤J) :
    ∃ Q : List DegreeGateCompletionSlot,
      Q.count .repeated=r ∧ Q.count .fresh+r=xs.length ∧
      (A++[x])++xs∈degreeGateCompletionWords (offNativeDynamicRepeatNext T P V J) Q (A++[x]) := by
  classical
  have hU : V∪(A++[x]).toFinset = V∪A.toFinset := by
    ext j
    constructor
    · intro hj
      simp only [Finset.mem_union,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
        Finset.insert_empty,Finset.mem_singleton] at hj
      rcases hj with h|h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
      · simpa only [h] using hx
    · intro hj
      rcases Finset.mem_union.mp hj with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left [x] (List.mem_toFinset.mp h)))
  have hPaid : offNativeRepeatDebt V (A++[x])=1 := by
    unfold offNativeRepeatDebt
    rw [hU,hPre,List.length_append]
    simp
    omega
  exact off_native_repeat_completion_quota T P V J (A++[x]) xs r
    (off_native_paid_one_repeat_leaves_quota V _ _ r hPaid hWhole) hLive hLength

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

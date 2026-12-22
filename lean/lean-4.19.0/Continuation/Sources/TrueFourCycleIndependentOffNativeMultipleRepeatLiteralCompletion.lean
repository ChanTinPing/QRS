module

public import TrueFourCycleIndependentOffNativeMultipleRepeatActualInventory
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The finite completion law is a literal append-only chronology.
This gives exact conditional slot tests on the final raw word;
there is no independence premise for a later repeated label. -/
theorem off_native_completion_exact_append {X : Type*} [DecidableEq X]
    (next : List X→DegreeGateCompletionSlot→Finset X)
    (Q : List DegreeGateCompletionSlot) (P V : List X) (hLen : Q.length=V.length) :
    P++V∈degreeGateCompletionWords next Q P ↔
      ∀ j (hQ : j<Q.length) (hV : j<V.length), V[j]'hV∈next (P++V.take j) (Q[j]'hQ) := by
  induction Q generalizing P V with
  | nil =>
    have hV : V=[] := List.length_eq_zero_iff.mp (by simpa using hLen.symm)
    subst V
    simp [degreeGateCompletionWords]
  | cons q Q ih =>
    cases V with
    | nil => simp at hLen
    | cons v V =>
      have hL : Q.length=V.length := by simpa using hLen
      change P++v::V∈(next P q).biUnion
        (fun x=>degreeGateCompletionWords next Q (P++[x])) ↔ _
      have hPrefix : ∀ (Q' : List DegreeGateCompletionSlot) (R Y : List X),
          Y∈degreeGateCompletionWords next Q' R→R.IsPrefix Y := by
        intro Q' R Y hY
        induction Q' generalizing R with
        | nil =>
          have hEq : Y=R := by simpa [degreeGateCompletionWords] using hY
          exact ⟨[],by simp [hEq]⟩
        | cons k A ih' =>
          obtain ⟨w,_,hW⟩ := Finset.mem_biUnion.mp hY
          exact (show R.IsPrefix (R++[w]) from ⟨[w],rfl⟩).trans (ih' _ hW)
      constructor
      · intro h j hj hj'
        obtain ⟨w,hw,hW⟩ := Finset.mem_biUnion.mp h
        have hwv : w=v := by
          obtain ⟨Z,hZ⟩ := hPrefix Q (P++[w]) _ hW
          have hz : w::Z=v::V := List.append_cancel_left (by simpa only [List.append_assoc,List.singleton_append] using hZ)
          exact (List.cons.inj hz).1
        subst w
        cases j with
        | zero => simpa using hw
        | succ j =>
          have hR : (P++[v])++V∈degreeGateCompletionWords next Q (P++[v]) := by
            simpa only [List.append_assoc,List.singleton_append] using hW
          have hJ := (ih (P++[v]) V hL).mp hR j (by simpa using hj) (by simpa using hj')
          simpa [List.append_assoc] using hJ
      · intro h
        have hHead := h 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero,List.take_zero,List.append_nil] at hHead
        refine Finset.mem_biUnion.mpr ⟨v,hHead,?_⟩
        have hR : (P++[v])++V∈degreeGateCompletionWords next Q (P++[v]) := by
          apply (ih (P++[v]) V hL).mpr
          intro j hQ hV
          have hj := h (j+1) (by simpa) (by simpa)
          simp at hj
          rw [List.append_assoc,List.singleton_append]
          exact hj
        simpa only [List.append_assoc,List.singleton_append] using hR

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

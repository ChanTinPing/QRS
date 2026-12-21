module

public import TrueFourCycleIndependentOffNativeMultipleRepeatTagRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_dynamic_tag_readback
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J : ℕ)
    (Q : List DegreeGateCompletionSlot) (S W : List ℕ)
    (h : W∈degreeGateCompletionWords (offNativeDynamicRepeatNext T P V J) Q S) :
    W.length=S.length+Q.length ∧ ∀ q∈Q,q=.repeated ∨ q=.fresh := by
  classical
  induction Q generalizing S with
  | nil =>
    have hW : W=S := by simpa [degreeGateCompletionWords] using h
    simp [hW]
  | cons q Q ih =>
    obtain ⟨x,hx,hW⟩ := mem_biUnion.mp h
    obtain ⟨hLen,hQ⟩ := ih (S++[x]) hW
    have hq : q=.repeated ∨ q=.fresh := by
      cases q
      · exact Or.inr rfl
      · exact Or.inl rfl
      · simp [offNativeDynamicRepeatNext] at hx
    constructor
    · simp only [List.length_append,List.length_singleton] at hLen
      simp only [List.length_cons]
      omega
    · intro q' hq'
      exact (List.mem_cons.mp hq').elim (fun h=>h.symm ▸ hq) (hQ q')

theorem off_native_actual_paid_tag_roster_mem
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J : ℕ)
    (Q : List DegreeGateCompletionSlot) (S W : List ℕ)
    (h : W∈degreeGateCompletionWords (offNativeDynamicRepeatNext T P V J) Q S)
    (r : ℕ) (hr : Q.count .repeated=r) :
    Q∈offNativeRepeatTagRoster (W.length-S.length) r := by
  obtain ⟨hLen,hSlots⟩ := off_native_dynamic_tag_readback T P V J Q S W h
  exact off_native_repeat_tag_roster_mem Q _ r (by omega) hr hSlots

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

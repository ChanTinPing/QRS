module

public import TrueFourCycleIndependentOffNativeMultipleRepeatChronologicalDebt
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The same actual word, paid prefix, extra chord and physical mark
survive the change of tag list. There is no new event test, clock,
host, mark, or multiplication of completion probabilities. -/
theorem off_native_actual_multi_repeat_inventory_retag
    (N s J : ℕ) (A : Finset Offer) (G : Graph)
    (Q : List DegreeGateCompletionSlot) (P₀ : ℕ→Option (ℕ×Bool)) (x : Edge)
    (P : DegreeGatePlanLabels N s→List ℕ→Edge)
    (S : DegreeGatePlanLabels N s→List ℕ)
    (ends : DegreeGatePlanLabels N s→List ℕ→Edge×Edge)
    (f : DegreeGatePlanLabels N s) (W : List ℕ) (τ : Offer) (r : ℕ)
    (hMem : (f,S f++W,τ)∈degreeGateHostActualRepeatedInventory N s A Q P₀ x P S ends G)
    (hQ : Q.length=W.length) (hLength : (S f).length+W.length≤J)
    (hDebt : r ≤ offNativeRepeatDebt
      (((univ : Finset (Fin (s+2))).image fun j=>(f j).val)∪(S f).toFinset) W) :
    ∃ Q' : List DegreeGateCompletionSlot, Q'.count .repeated=r ∧
      Q'.count .fresh+r=W.length ∧
      (f,S f++W,τ)∈offNativeActualMultiRepeatPaidInventory N s J A Q' P₀ x P S
        (fun g L =>
          let F := ends g L
          (liveProposals A G).filter fun t =>
            canonicalEdge F.1.1 F.1.2∈t.edges ∧ canonicalEdge F.2.1 F.2.2∈t.edges) G := by
  classical
  let V := (univ : Finset (Fin (s+2))).image fun j=>(f j).val
  let T := liveProposals A G
  unfold degreeGateHostActualRepeatedInventory degreeGatePaidMarkerCompletions at hMem
  obtain ⟨f',hf',h'⟩ := mem_biUnion.mp hMem
  obtain ⟨L,hL,h'⟩ := mem_biUnion.mp h'
  obtain ⟨τ',hτ',heq⟩ := mem_image.mp h'
  cases heq
  have hLocal := (off_native_completion_exact_append
    (degreeGateHostNext T (P f) V) Q (S f) W hQ).mp hL
  have hLive (i : ℕ) (hi : i<W.length) :
      W[i]'hi∈degreeGateHostBirthOptions T (P f (S f++W.take i)).1 (P f (S f++W.take i)).2 := by
    have hj : i<Q.length := by omega
    specialize hLocal i hj hi
    cases h : Q[i]'hj with
    | fresh => simpa only [h,degreeGateHostNext] using hLocal
    | repeated =>
      rw [h] at hLocal
      exact (mem_inter.mp hLocal).1
    | fixed => simp [h,degreeGateHostNext] at hLocal
  obtain ⟨Qs,hRs,hFs,hLs⟩ :=
    off_native_repeat_completion_quota T (P f) V J (S f) W r hDebt hLive hLength
  refine ⟨Qs,hRs,hFs,?_⟩
  unfold offNativeActualMultiRepeatPaidInventory
  exact mem_biUnion.mpr ⟨f,hf',mem_biUnion.mpr ⟨S f++W,hLs,mem_image.mpr ⟨τ,hτ',rfl⟩⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

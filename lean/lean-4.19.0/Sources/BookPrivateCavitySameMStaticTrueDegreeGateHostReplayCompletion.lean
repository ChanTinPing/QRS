module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedDecode
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualInventory
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateHostRepeatedTail (r : ℕ) : List DegreeGateCompletionSlot :=
  .repeated :: List.replicate r .fresh

@[simp] theorem degree_gate_host_repeated_tail_count (r : ℕ) :
    (degreeGateHostRepeatedTail r).count .repeated=1 := by
  have H : (List.replicate r DegreeGateCompletionSlot.fresh).count .repeated=0 := by
    apply List.count_eq_zero.mpr
    simp
  simp [degreeGateHostRepeatedTail,H]

@[simp] theorem degree_gate_host_fresh_tail_count (r : ℕ) :
    (degreeGateHostRepeatedTail r).count .fresh=r := by
  simp [degreeGateHostRepeatedTail]

/-- A real replay after its prefix belongs to the charged completion inventory.
    Only the first continuation is restricted to previously labelled vertices. -/
theorem degree_gate_host_replayed_completion
    (T : Finset Offer) (P : ℕ → Option (ℕ×Bool)) (root : ℕ×ℕ)
    (J : List ((ℕ×ℕ)×ℕ)) (s : ℕ) (V : Finset ℕ)
    (hS : s < J.length)
    (hReplay : degreeGateHostPlanReplay root P (J.map Prod.snd)=J)
    (hBirth : ∀ z ∈ J, z.2∈degreeGateHostBirthOptions T z.1.1 z.1.2)
    (hOld : J[s].2∈V) :
    let W := J.map Prod.snd
    let next := fun L => degreeGateHostPlanParent root P (degreeGateHostPlanReplay root P L)
    W ∈ degreeGateCompletionWords (degreeGateHostNext T next V)
      (degreeGateHostRepeatedTail (J.length-s-1)) (W.take s) := by
  intro W next
  have hWL : W.length=J.length := by simp [W]
  let A := W.drop s
  let S := W.take s
  let Q := degreeGateHostRepeatedTail (J.length-s-1)
  have hQ : Q.length=A.length := by simp [Q,A,degreeGateHostRepeatedTail,hWL]; omega
  have hW : S++A=W := List.take_append_drop s W
  change W ∈ degreeGateCompletionWords (degreeGateHostNext T next V) Q S
  rw [←hW]
  apply degree_gate_host_completion_mem_trace T next V S A Q hQ
  intro i
  have hI : s+i.val<J.length := by
    have hi := i.isLt
    simp [A,hWL] at hi
    omega
  have hIW : s+i.val<W.length := by rwa [hWL]
  have hParent := degree_gate_host_plan_replay_get root P W ⟨s+i.val,hIW⟩
  have hCon : (degreeGateHostPlanReplay root P W)[s+i.val]?=J[s+i.val]? :=
    congrArg (fun L => L[s+i.val]?) hReplay
  have hi₀ : s+i.val<(degreeGateHostPlanReplay root P W).length := by simpa using hIW
  rw [List.getElem?_eq_getElem hI,List.getElem?_eq_getElem hi₀] at hCon
  have hF : (degreeGateHostPlanReplay root P W)[s+i.val].1=J[s+i.val].1 :=
    congrArg Prod.fst (Option.some.inj hCon)
  have hN : next (S++A.take i.val)=J[s+i.val].1 := by
    have hTake : S++A.take i.val = W.take (s+i.val) := List.take_add.symm
    rw [hTake]
    exact hParent.symm.trans hF
  have hLabel : A[i.val]=J[s+i.val].2 := by simp [A,W,List.getElem_drop]
  rw [hLabel]
  have hBase : J[s+i.val].2 ∈ degreeGateHostBirthOptions T
      (next (S++A.take i.val)).1 (next (S++A.take i.val)).2 := by
    rw [hN]
    exact hBirth _ (List.getElem_mem hI)
  by_cases h : i.val=0
  · have hSlot' : Q[i.val]?=some DegreeGateCompletionSlot.repeated := by
      simp [Q,degreeGateHostRepeatedTail,h]
    have hSlot := (List.getElem?_eq_some_iff.mp hSlot').choose_spec
    rw [hSlot,degreeGateHostNext]
    exact mem_inter.mpr ⟨hBase,by simpa [h] using hOld⟩
  · have hI' : i.val < Q.length := hQ.symm ▸ i.isLt
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hj' : j < J.length-s-1 := by
      simp [Q,degreeGateHostRepeatedTail,hj] at hI'
      omega
    have hSlot' : Q[i.val]?=some DegreeGateCompletionSlot.fresh := by
      have hj'' : j < (List.replicate (J.length-s-1) DegreeGateCompletionSlot.fresh).length := by simpa using hj'
      simp [Q,degreeGateHostRepeatedTail,hj,List.getElem?_eq_getElem hj'']
    have hSlot := (List.getElem?_eq_some_iff.mp hSlot').choose_spec
    simpa only [hSlot,degreeGateHostNext] using hBase

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

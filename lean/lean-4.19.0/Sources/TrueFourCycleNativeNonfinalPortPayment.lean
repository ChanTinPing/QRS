module

public import TrueFourCycleNativePrefixEndpointRoot
public import TrueFourCycleNativeIncomingInvocationPaid
@[expose] public section

/-! Extract the exact real invocation paying every nonfinal spoke/rim
port of one recorded interval. A merely eligible next face does not
pay anything. The selected invocation precedes the cut in the same
job, so its full incoming assessment lies inside the old prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem recordedConeRoute.nonfinal_port_has_invocation
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    {r c : C} {ls : List (Fin L×O)} (hR : recordedConeRoute P τ xs r ls c)
    (i a : Fin L) (hPar : (P.data r).parent=some (τ i))
    (hFocus : (P.data r).focus=coneIncomingCharge v vs dir i)
    (hA : a∈(i::ls.map Prod.fst).dropLast) :
    ∃ r' o j, Action.invoke r' o∈xs ∧ P.kind o=τ j ∧
      (P.data r').parent=some (τ a) ∧ (P.data r').focus=coneIncomingCharge v vs dir a := by
  induction ls generalizing r i with
  | nil => simp at hA
  | cons z ls ih =>
    obtain ⟨j,o⟩ := z
    obtain ⟨hi,hK,hTail⟩ := hR
    simp only [List.map_cons,List.dropLast_cons_cons] at hA
    rcases List.mem_cons.mp hA with rfl|hA'
    · exact ⟨r,o,j,hi,hK,hPar,hFocus⟩
    · have ho := (hCh.invoked_face_known P hi).1
      have hP := (P.childParent r o ho).trans (congrArg some hK)
      have hF : (P.data (P.next o)).focus=coneIncomingCharge v vs dir j := by
        have hf : (P.data r).focus⊆coneIncomingCharge v vs dir i := hFocus ▸ Finset.Subset.rfl
        cases dir
        · exact (native_cone_next_gate_backward P v vs hv τ hτ ho i j hPar hK hf).2
        · exact (native_cone_next_gate_forward P v vs hv τ hτ ho i j hPar hK hf).2
      exact ih hTail j hP hF hA'

theorem oldPrefix_membership_extracts_entire_preceding_assay
    {X : Type*} {a : X} {localHead wholeJob : List X}
    (hHead : localHead<+:wholeJob) (hMem : a∈localHead) :
    ∃ before after, wholeJob=before++a::after ∧ before⊆localHead := by
  obtain ⟨u,v,hU⟩ := List.append_of_mem hMem
  obtain ⟨t,hT⟩ := hHead
  refine ⟨u,v++t,?_,?_⟩
  · rw [←hT,hU,List.append_assoc,List.cons_append]
  · rw [hU]
    exact (List.prefix_append u (a::v)).subset

end
end JSP960.TrueFourCycle


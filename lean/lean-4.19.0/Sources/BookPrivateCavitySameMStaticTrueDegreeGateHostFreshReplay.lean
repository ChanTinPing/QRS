module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLiveBirthOptions
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_host_fresh_replay_mem
    (T : Finset Offer) (P : ℕ → Option (ℕ×Bool)) (root : ℕ×ℕ)
    (J : List ((ℕ×ℕ)×ℕ))
    (hReplay : degreeGateHostPlanReplay root P (J.map Prod.snd)=J)
    (hBirth : ∀ z ∈ J, z.2∈degreeGateHostBirthOptions T z.1.1 z.1.2) :
    let L := J.map Prod.snd
    let next := fun y => degreeGateHostPlanParent root P (degreeGateHostPlanReplay root P y)
    L ∈ degreeGateCompletionWords (degreeGateHostNext T next ∅)
      (List.replicate J.length .fresh) [] := by
  intro L next
  nth_rewrite 1 [←List.nil_append L]
  apply degree_gate_host_completion_mem_trace T next ∅ [] L (List.replicate J.length .fresh) (by simp [L])
  intro i
  have hI : i.val<J.length := by simpa [L] using i.isLt
  have hParent := degree_gate_host_plan_replay_get root P L i
  have hCon := congrArg (fun S : List ((ℕ×ℕ)×ℕ) => S[i.val]?) hReplay
  have hi₀ : i.val<(degreeGateHostPlanReplay root P L).length := by simp [i.isLt]
  change (degreeGateHostPlanReplay root P L)[i.val]?=J[i.val]? at hCon
  rw [List.getElem?_eq_getElem hI,List.getElem?_eq_getElem hi₀] at hCon
  have hEq : next (L.take i.val)=J[i.val].1 :=
    hParent.symm.trans (congrArg Prod.fst (Option.some.inj hCon))
  simp only [List.nil_append,List.getElem_replicate,degreeGateHostNext,hEq]
  simpa [L] using hBirth _ (List.getElem_mem hI)

theorem degree_gate_host_fresh_roster_card
    (T : Finset Offer) (P : ℕ → Option (ℕ×Bool)) (root : ℕ×ℕ) (u L : ℕ)
    (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤L) :
    let next := fun y => degreeGateHostPlanParent root P (degreeGateHostPlanReplay root P y)
    (degreeGateCompletionWords (degreeGateHostNext T next ∅) (List.replicate u .fresh) []).card ≤ L^u := by
  intro next
  have hCount : (List.replicate u DegreeGateCompletionSlot.fresh).count .repeated=0 := by
    apply List.count_eq_zero.mpr
    simp
  simpa [hCount] using degree_gate_host_completion_card T next ∅ L hRow [] (List.replicate u .fresh)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

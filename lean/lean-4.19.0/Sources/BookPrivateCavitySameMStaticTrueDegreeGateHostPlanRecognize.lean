module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_host_plan_replay_of_relations (root : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (Z : List ((ℕ×ℕ)×ℕ))
    (hZ : ∀ i : Fin Z.length,Z[i.val].1=degreeGateHostPlanParent root P (Z.take i.val)) :
    degreeGateHostPlanReplay root P (Z.map Prod.snd)=Z := by
  induction Z using List.reverseRecOn with
  | nil => rfl
  | append_singleton A z ih =>
    have hA (i : Fin A.length) : A[i.val].1=degreeGateHostPlanParent root P (A.take i.val) := by
      have hi : i.val<(A++[z]).length := by simp; omega
      have H := hZ ⟨i.val,hi⟩
      change (A++[z])[i.val].1=degreeGateHostPlanParent root P ((A++[z]).take i.val) at H
      rw [List.getElem_append_left i.isLt,List.take_append_of_le_length i.isLt.le] at H
      exact H
    have hLast : z.1 = degreeGateHostPlanParent root P A := by
      have H := hZ ⟨A.length,by simp⟩
      simpa [List.getElem_append_right,List.take_left] using H
    rw [List.map_append,List.map_singleton,degree_gate_host_plan_replay_snoc,ih hA]
    dsimp only
    rw [←hLast,Prod.eta]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanRelabel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_host_plan_replay_append_prefix (root : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (V W : List ℕ) :
    degreeGateHostPlanReplay root P V <+: degreeGateHostPlanReplay root P (V++W) := by
  unfold degreeGateHostPlanReplay
  rw [List.foldl_append]
  generalize List.foldl _ [] V=F
  induction W generalizing F with
  | nil => simp
  | cons w W ih =>
    simp only [List.foldl_cons]
    exact (show F <+: F++[(degreeGateHostPlanParent root P F,w)] from List.prefix_append F _).trans (ih _)

theorem degree_gate_host_plan_replay_take (root : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (B : List ℕ) (i : ℕ) :
    (degreeGateHostPlanReplay root P B).take i = degreeGateHostPlanReplay root P (B.take i) := by
  have H := degree_gate_host_plan_replay_append_prefix root P (B.take i) (B.drop i)
  rw [List.take_append_drop] at H
  obtain ⟨Z,hZ⟩ := H
  have hLen : (degreeGateHostPlanReplay root P (B.take i)).length=min i B.length := by simp
  by_cases hi : i≤B.length
  · rw [←hZ]
    let A := degreeGateHostPlanReplay root P (B.take i)
    change (A++Z).take i=A
    have hA : A.length=i := hLen.trans (Nat.min_eq_left hi)
    simpa only [hA] using (List.take_left (l₁:=A) (l₂:=Z))
  · have hb : B.length ≤ i := le_of_not_ge hi
    rw [List.take_of_length_le hb,List.take_of_length_le (by simpa using hb)]

theorem degree_gate_host_plan_replay_get (root : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (B : List ℕ) (i : Fin B.length) :
    ((degreeGateHostPlanReplay root P B)[i.val]'(by simp)).1 =
      degreeGateHostPlanParent root P (degreeGateHostPlanReplay root P (B.take i.val)) := by
  let F := degreeGateHostPlanReplay root P B
  have hTake := degree_gate_host_plan_replay_take root P B (i.val+1)
  rw [List.take_succ_eq_append_getElem i.isLt,degree_gate_host_plan_replay_snoc] at hTake
  have hQ := congrArg (fun L : List ((ℕ×ℕ)×ℕ) => L[i.val]?) hTake
  have hLen : (degreeGateHostPlanReplay root P (B.take i.val)).length = i.val := by
    simp [Nat.min_eq_left i.isLt.le]
  have hi : i.val < (F.take (i.val+1)).length := by simp [F,Nat.lt_min,i.isLt]
  dsimp only at hQ
  change (F.take (i.val+1))[i.val]? = _ at hQ
  rw [List.getElem?_eq_getElem hi] at hQ
  simp only [List.getElem_take] at hQ
  have hLast := List.getElem?_concat_length (l:=degreeGateHostPlanReplay root P (B.take i.val))
    (a:=(degreeGateHostPlanParent root P (degreeGateHostPlanReplay root P (B.take i.val)),B[i.val]))
  rw [hLen] at hLast
  rw [hLast] at hQ
  exact congrArg Prod.fst (Option.some.inj hQ)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

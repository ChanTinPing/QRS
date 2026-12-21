module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanRelabel
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPaidTemplateMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateSymbolicTrace (P : ℕ→Option (ℕ×Bool)) (s : ℕ) :=
  degreeGateHostPlanReplay (0,1) P (List.range' 2 s)

theorem degree_gate_symbolic_trace_snoc (P : ℕ→Option (ℕ×Bool)) (s : ℕ) :
    degreeGateSymbolicTrace P (s+1) =
      let F := degreeGateSymbolicTrace P s
      F ++ [(degreeGateHostPlanParent (0,1) P F,s+2)] := by
  have h : List.range' 2 (s+1) = List.range' 2 s ++ [s+2] := by
    rw [←List.range'_append_1 (s:=2) (m:=s) (n:=1)]
    simp [List.range',Nat.add_comm]
  unfold degreeGateSymbolicTrace
  rw [h,degree_gate_host_plan_replay_snoc]

theorem degree_gate_symbolic_trace_legal (P : ℕ→Option (ℕ×Bool)) (s : ℕ) :
    ∀ z∈degreeGateSymbolicTrace P s,
      z.1.1≠z.1.2 ∧ z.1.1<z.2 ∧ z.1.2<z.2 ∧ z.2<s+2 := by
  induction s with
  | zero => simp [degreeGateSymbolicTrace,degreeGateHostPlanReplay]
  | succ s ih =>
    rw [degree_gate_symbolic_trace_snoc]
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨hNe,hA,hB,hN⟩ := ih z hz
      exact ⟨hNe,hA,hB,by omega⟩
    · obtain rfl := List.mem_singleton.mp hz
      let F := degreeGateSymbolicTrace P s
      change (degreeGateHostPlanParent (0,1) P F).1 ≠ (degreeGateHostPlanParent (0,1) P F).2 ∧
        (degreeGateHostPlanParent (0,1) P F).1 < s+2 ∧
        (degreeGateHostPlanParent (0,1) P F).2 < s+2 ∧ s+2<s+1+2
      unfold degreeGateHostPlanParent
      cases h : P F.length with
      | none => simp
      | some z =>
        obtain ⟨j,b⟩ := z
        dsimp only
        cases hLook : F[j]? with
        | none => simp
        | some q =>
          obtain ⟨a,n⟩ := q
          have hm := List.mem_of_getElem? hLook
          obtain ⟨_,h₁,h₂,h₃⟩ := ih (a,n) hm
          change a.1<n at h₁
          change a.2<n at h₂
          change n<s+2 at h₃
          cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem degree_gate_symbolic_birth_label (P : ℕ→Option (ℕ×Bool)) (s : ℕ) (i : Fin s) :
    ((degreeGateSymbolicTrace P s)[i.val]'(by simp [degreeGateSymbolicTrace])).2 = i.val+2 := by
  have H := degree_gate_host_plan_replay_labels (0,1) P (List.range' 2 s)
  have H' := congrArg (fun F : List ℕ => F[i.val]?) H
  simp only [List.getElem?_map,List.getElem?_range',i.isLt,if_true,one_mul] at H'
  rw [List.getElem?_eq_getElem (by simp [degreeGateSymbolicTrace])] at H'
  exact (Option.some.inj H').trans (Nat.add_comm _ _)

def degreeGateSymbolicParents (P : ℕ→Option (ℕ×Bool)) (s : ℕ) (i : Fin s) : ℕ×ℕ :=
  (degreeGateSymbolicTrace P s)[i.val]'(by simp [degreeGateSymbolicTrace]) |>.1

theorem degree_gate_symbolic_parents (P : ℕ→Option (ℕ×Bool)) (s : ℕ) :
    ∀ i : Fin s, (degreeGateSymbolicParents P s i).1 ≠ (degreeGateSymbolicParents P s i).2 ∧
      (degreeGateSymbolicParents P s i).1 < i.val+2 ∧ (degreeGateSymbolicParents P s i).2 < i.val+2 := by
  intro i
  have hi : i.val<(degreeGateSymbolicTrace P s).length := by simp [degreeGateSymbolicTrace]
  have h := degree_gate_symbolic_trace_legal P s _ (List.getElem_mem hi)
  have hL := degree_gate_symbolic_birth_label P s i
  rw [hL] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

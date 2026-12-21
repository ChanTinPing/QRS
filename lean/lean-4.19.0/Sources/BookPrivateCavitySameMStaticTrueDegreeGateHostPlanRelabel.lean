module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompletionTrace
public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedRealize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGatePlanRelabel (f : ℕ→ℕ) (z : (ℕ×ℕ)×ℕ) : (ℕ×ℕ)×ℕ :=
  (degreeGatePairMap f z.1,f z.2)

theorem degree_gate_host_plan_parent_relabel (f : ℕ→ℕ) (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (F : List ((ℕ×ℕ)×ℕ)) :
    degreeGateHostPlanParent (degreeGatePairMap f e) P (F.map (degreeGatePlanRelabel f)) =
      degreeGatePairMap f (degreeGateHostPlanParent e P F) := by
  unfold degreeGateHostPlanParent
  rw [List.length_map]
  cases he : P F.length with
  | none => rfl
  | some J =>
    obtain ⟨i,b⟩ := J
    dsimp only
    rw [List.getElem?_map]
    cases hF : F[i]? with
    | none => rfl
    | some F =>
      obtain ⟨a,z⟩ := F
      cases b <;> rfl

theorem degree_gate_host_plan_replay_relabel (f : ℕ→ℕ) (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (B : List ℕ) :
    degreeGateHostPlanReplay (degreeGatePairMap f e) P (B.map f) =
      (degreeGateHostPlanReplay e P B).map (degreeGatePlanRelabel f) := by
  induction B using List.reverseRecOn with
  | nil => rfl
  | append_singleton B n ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,degree_gate_host_plan_replay_snoc]
    rw [ih,degree_gate_host_plan_parent_relabel]
    rfl

theorem degree_gate_host_plan_replay_labels (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool)) (B : List ℕ) :
    (degreeGateHostPlanReplay e P B).map Prod.snd=B := by
  induction B using List.reverseRecOn with
  | nil => rfl
  | append_singleton B n ih => simp [degree_gate_host_plan_replay_snoc,ih]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

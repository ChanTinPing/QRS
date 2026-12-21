module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateHostPlanParent (root : ℕ×ℕ) (P : ℕ → Option (ℕ×Bool))
    (F : List ((ℕ×ℕ)×ℕ)) : ℕ×ℕ :=
  match P F.length with
  | none => root
  | some (j,b) => match F[j]? with
    | none => root
    | some (e,w) => (if b then e.1 else e.2,w)

def degreeGateHostPlanReplay (root : ℕ×ℕ) (P : ℕ → Option (ℕ×Bool)) (B : List ℕ) :
    List ((ℕ×ℕ)×ℕ) :=
  B.foldl (fun F w => F++[(degreeGateHostPlanParent root P F,w)]) []

@[simp] theorem degree_gate_host_plan_replay_snoc (root : ℕ×ℕ) (P : ℕ → Option (ℕ×Bool))
    (B : List ℕ) (z : ℕ) :
    degreeGateHostPlanReplay root P (B++[z]) =
      let F := degreeGateHostPlanReplay root P B
      F ++ [(degreeGateHostPlanParent root P F,z)] := by
  simp [degreeGateHostPlanReplay,List.foldl_append]

@[simp] theorem degree_gate_host_plan_replay_length (root : ℕ×ℕ) (P : ℕ → Option (ℕ×Bool))
    (B : List ℕ) : (degreeGateHostPlanReplay root P B).length=B.length := by
  induction B using List.reverseRecOn with
  | nil => rfl
  | append_singleton L z ih =>
    simp [degree_gate_host_plan_replay_snoc,ih]

theorem degree_gate_host_completion_mem_trace (T : Finset Offer) (P : List ℕ→ℕ×ℕ)
    (V : Finset ℕ) (S B : List ℕ) (Q : List DegreeGateCompletionSlot)
    (hQ : Q.length=B.length)
    (hB : ∀ i : Fin B.length,
      B[i.val]∈degreeGateHostNext T P V (S++B.take i.val) (Q[i.val]'(hQ.symm ▸ i.isLt))) :
    S++B∈degreeGateCompletionWords (degreeGateHostNext T P V) Q S := by
  induction Q generalizing S B with
  | nil =>
    have hB' : B=[] := by simpa using hQ.symm
    simp [hB',degreeGateCompletionWords]
  | cons q Q ih =>
    cases B with
    | nil => simp at hQ
    | cons b B =>
      have hb := hB ⟨0,by simp⟩
      simp only [List.take_zero,List.append_nil,List.getElem_cons_zero] at hb
      have hQB : Q.length=B.length := by simpa using hQ
      have hb' (i : Fin B.length) :
          B[i.val]∈degreeGateHostNext T P V ((S++[b])++B.take i.val)
            (Q[i.val]'(hQB.symm ▸ i.isLt)) := by
        have H := hB ⟨i.val+1,by simp⟩
        simpa [List.take_succ_cons,List.append_assoc] using H
      rw [degreeGateCompletionWords,mem_biUnion]
      exact ⟨b,hb,by simpa [List.append_assoc] using ih (S++[b]) B hQB hb'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

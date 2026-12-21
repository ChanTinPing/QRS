module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanPrefix
public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedRealize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateOrientedTrace : (ℕ×ℕ) → List (ℕ×Bool) → List ((ℕ×ℕ)×ℕ)
  | _, [] => []
  | e,b::L => (e,b.1)::degreeGateOrientedTrace (degreeGateOrientedNext e b) L

theorem degree_gate_oriented_trace_length (root : ℕ×ℕ) (A : List (ℕ×Bool)) :
    (degreeGateOrientedTrace root A).length=A.length := by
  induction A generalizing root with
  | nil => rfl
  | cons x L ih => simp [degreeGateOrientedTrace,ih]

theorem degree_gate_oriented_trace_spokes_live (G : Graph) (T : Finset Offer)
    (hT : ∀ t∈T,Eligible G t) (e : ℕ×ℕ) (p : Option Offer) (W : DegreeGateWord)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W) :
    ∀ z∈degreeGateOrientedTrace e (degreeGateOrientedWords e W),
      canonicalEdge z.1.1 z.2∈G ∧ canonicalEdge z.1.2 z.2∈G := by
  have hArc (B : List (ℕ×Bool)) (f : ℕ×ℕ) (a : (ℕ×ℕ)×ℕ)
      (ha : a∈degreeGateOrientedTrace f B) :
      (a.1.1,a.2)∈degreeGateOrientedArcList f B ∧ (a.1.2,a.2)∈degreeGateOrientedArcList f B := by
    induction B generalizing f with
    | nil => simp [degreeGateOrientedTrace] at ha
    | cons b B ih =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h₁,h₂⟩ := ih _ ha
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)⟩
  intro z hz
  have h := hArc _ _ _ hz
  exact ⟨degree_gate_oriented_word_arcs_live G T hT e p W hW _ h.1,
    degree_gate_oriented_word_arcs_live G T hT e p W hW _ h.2⟩

theorem degree_gate_oriented_trace_at_cons (e : ℕ×ℕ) (b : ℕ×Bool)
    (B : List (ℕ×Bool)) (n : ℕ) :
    (degreeGateOrientedTrace e (b::B))[n+1]? =
      (degreeGateOrientedTrace (degreeGateOrientedNext e b) B)[n]? := rfl

theorem degree_gate_oriented_trace_at_successor (e : ℕ×ℕ) (B : List (ℕ×Bool)) (i : ℕ)
    (b : ℕ×Bool) (p : (ℕ×ℕ)×ℕ)
    (hb : B[i]? = some b) (hp : (degreeGateOrientedTrace e B)[i]? = some p) :
    (degreeGateOrientedTrace e B)[i+1]? =
      (B[i+1]?).map (fun q => (degreeGateOrientedNext p.1 b,q.1)) := by
  induction B generalizing e i with
  | nil => simp at hb
  | cons z B ih =>
    cases i with
    | zero =>
      have he : z=b := Option.some.inj hb
      have hP : (e,z.1)=p := Option.some.inj hp
      subst b p
      cases B <;> rfl
    | succ i =>
      exact ih (degreeGateOrientedNext e z) i hb hp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

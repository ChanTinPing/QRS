module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGatePairMap (f : ℕ→ℕ) (e : ℕ×ℕ) : ℕ×ℕ := (f e.1,f e.2)
def degreeGateStepMap (f : ℕ→ℕ) (z : ℕ×Bool) : ℕ×Bool := (f z.1,z.2)

def degreeGateOrientedArcList : (ℕ×ℕ) → List (ℕ×Bool) → List (ℕ×ℕ)
  | _, [] => []
  | e,b::B => (e.1,b.1)::(e.2,b.1)::degreeGateOrientedArcList (degreeGateOrientedNext e b) B

theorem degree_gate_oriented_next_relabel (f : ℕ→ℕ) (e : ℕ×ℕ) (b : ℕ×Bool) :
    degreeGateOrientedNext (degreeGatePairMap f e) (degreeGateStepMap f b) =
      degreeGatePairMap f (degreeGateOrientedNext e b) := by
  obtain ⟨z,b⟩ := b
  cases b <;> rfl

theorem degree_gate_oriented_arclist_relabel (f : ℕ→ℕ) (e : ℕ×ℕ) (B : List (ℕ×Bool)) :
    degreeGateOrientedArcList (degreeGatePairMap f e) (B.map (degreeGateStepMap f)) =
      (degreeGateOrientedArcList e B).map (degreeGatePairMap f) := by
  induction B generalizing e with
  | nil => rfl
  | cons b B ih =>
    simp only [List.map_cons,degreeGateOrientedArcList,degree_gate_oriented_next_relabel,ih]
    rfl

theorem degree_gate_oriented_word_arcs_live (g : Graph) (T : Finset Offer) (hT : ∀ t∈T,Eligible g t)
    (e : ℕ×ℕ) (p : Option Offer) (W : DegreeGateWord)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W) :
    ∀ x∈degreeGateOrientedArcList e (degreeGateOrientedWords e W),
      degreeGateOrderedState x∈g := by
  induction W generalizing e p with
  | nil => simp [degreeGateOrientedWords,degreeGateOrientedArcList]
  | cons z W ih =>
    obtain ⟨hZ,_,hz,hz₀,hz₁,hW⟩ := hW
    let b := degreeGateOrientedLabel e z
    let q := degreeGateOrientedNext e b
    have hz' : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1 :=
      mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
    have hQ : degreeGateOrderedState q=z.2 := degree_gate_oriented_child_sound _ _ hz hz'
    have hw := ih q (some z.1) (hQ.symm ▸ hW)
    have h₁ : canonicalEdge e.1 b.1∈z.1.edges := by
      apply List.mem_toFinset.mp
      apply mem_of_mem_erase (a:=degreeGateOrderedState e)
      rw [degree_gate_ordered_pair_children _ _ hz]
      simp [b,degreeGateOrientedLabel]
    have h₂ : canonicalEdge e.2 b.1∈z.1.edges := by
      apply List.mem_toFinset.mp
      apply mem_of_mem_erase (a:=degreeGateOrderedState e)
      rw [degree_gate_ordered_pair_children _ _ hz]
      simp [b,degreeGateOrientedLabel]
    intro x hx
    change x∈(e.1,b.1)::(e.2,b.1)::degreeGateOrientedArcList q (degreeGateOrientedWords q W) at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (eligible_iff_edges.mp (hT z.1 hZ)) _ h₁
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (eligible_iff_edges.mp (hT z.1 hZ)) _ h₂
    · exact hw _ hx

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWordList
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateOrderedState (e : ℕ×ℕ) : Edge := canonicalEdge e.1 e.2

def degreeGateOrientedLabel (e : ℕ×ℕ) (z : Offer×Edge) : ℕ×Bool :=
  (degreeGateThird (degreeGateOrderedState e) z.1,
    decide (z.2 = canonicalEdge e.1 (degreeGateThird (degreeGateOrderedState e) z.1)))

def degreeGateOrientedNext (e : ℕ×ℕ) (b : ℕ×Bool) : ℕ×ℕ :=
  (if b.2 then e.1 else e.2,b.1)

theorem degree_gate_ordered_pair_children (e : ℕ×ℕ) (t : Offer)
    (he : degreeGateOrderedState e∈t.edges) :
    t.edges.toFinset.erase (degreeGateOrderedState e) =
    {canonicalEdge e.1 (degreeGateThird (degreeGateOrderedState e) t),
     canonicalEdge e.2 (degreeGateThird (degreeGateOrderedState e) t)} := by
  rw [(degree_gate_third_desc _ t he).2.2]
  by_cases h : e.1≤e.2
  · simp [degreeGateOrderedState,canonicalEdge,min_eq_left h,max_eq_right h]
  · have h' := le_of_not_ge h
    simp [degreeGateOrderedState,canonicalEdge,min_eq_right h',max_eq_left h',Finset.pair_comm]

theorem degree_gate_oriented_child_sound (e : ℕ×ℕ) (z : Offer×Edge)
    (h : degreeGateOrderedState e∈z.1.edges)
    (hz : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1) :
    degreeGateOrderedState (degreeGateOrientedNext e (degreeGateOrientedLabel e z)) = z.2 := by
  change z.2 ∈ z.1.edges.toFinset.erase (degreeGateOrderedState e) at hz
  rw [degree_gate_ordered_pair_children e z.1 h] at hz
  simp only [mem_insert,mem_singleton] at hz
  unfold degreeGateOrderedState degreeGateOrientedNext degreeGateOrientedLabel
  rcases hz with h|h
  · simp [h]
  · split_ifs with h' <;> simp_all

theorem degree_gate_oriented_step_injective (e : ℕ×ℕ) (z w : Offer×Edge)
    (hz : degreeGateOrderedState e∈z.1.edges) (hw : degreeGateOrderedState e∈w.1.edges)
    (hz' : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1)
    (hw' : w.2∈degreeGateFirstChildren (degreeGateOrderedState e) w.1)
    (h : degreeGateOrientedLabel e z = degreeGateOrientedLabel e w) : z=w := by
  apply Prod.ext
  · exact degree_gate_offer_third_injective _ _ _ hz hw (congrArg Prod.fst h)
  · rw [←degree_gate_oriented_child_sound e z hz hz',←degree_gate_oriented_child_sound e w hw hw',h]

def degreeGateOrientedWords : (ℕ×ℕ) → DegreeGateWord → List (ℕ×Bool)
  | _, [] => []
  | e,z::W =>
    let b := degreeGateOrientedLabel e z
    b::degreeGateOrientedWords (degreeGateOrientedNext e b) W

@[simp] theorem degree_gate_oriented_words_length (e : ℕ×ℕ) (W : DegreeGateWord) :
    (degreeGateOrientedWords e W).length = W.length := by
  induction W generalizing e with
  | nil => rfl
  | cons z W ih => simp [degreeGateOrientedWords,ih]

theorem degree_gate_oriented_words_injective (T : Finset Offer) (e : ℕ×ℕ)
    (p : Option Offer) (V W : DegreeGateWord)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (h : degreeGateOrientedWords e V = degreeGateOrientedWords e W) : V=W := by
  induction V generalizing e p W with
  | nil =>
    have hL := congrArg List.length h
    simpa using hL.symm
  | cons z V ih =>
    cases W with
    | nil =>
      have hL := congrArg List.length h
      simp at hL
    | cons w W =>
      obtain ⟨_,_,hz,hz₀,hz₁,hV⟩ := hV
      obtain ⟨_,_,hw,hw₀,hw₁,hW⟩ := hW
      change _ :: _ = _ :: _ at h
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      have hz' : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1 :=
        mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
      have hzw := degree_gate_oriented_step_injective e z w hz hw hz'
        (mem_erase.mpr ⟨hw₁,List.mem_toFinset.mpr hw₀⟩) h₁
      subst w
      let q := degreeGateOrientedNext e (degreeGateOrientedLabel e z)
      have hEQ : degreeGateOrderedState q = z.2 := degree_gate_oriented_child_sound e z hz hz'
      exact congrArg (List.cons z) (ih q _ _ (hEQ.symm ▸ hV) (hEQ.symm ▸ hW) h₂)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleNonincidentNativePrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

/-- The numeric four-root seed is the live rim set plus the designated
pivot's three edges. A non-rim chord on the pivot supplies one additional
early edge on top of the live rims, before counting the separate first
nonincident hit supplied by the canonical word. -/
theorem nonincident_rim_pivot_seed_card
    (rim live : Finset Edge) (z : Offer) (hR : live⊆rim) (hL : rim.card≤4)
    (hChord : ∃ c∈faceEdges z,c∉rim) :
    live.card+1≤(live∪faceEdges z).card ∧ (live∪faceEdges z).card≤7 := by
  obtain ⟨c,hC,hNot⟩ := hChord
  have hN : c∉live := fun h=>hNot (hR h)
  have hIn : insert c live⊆live∪faceEdges z := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_union_right _ hC
    · exact Finset.mem_union_left _ hv
  have hLo := Finset.card_le_card hIn
  rw [Finset.card_insert_of_not_mem hN] at hLo
  have hHi := Finset.card_union_le live (faceEdges z)
  rw [faceEdges_card] at hHi
  exact ⟨hLo,hHi.trans (Nat.add_le_add_right ((Finset.card_le_card hR).trans hL) 3)⟩

/-- Rewriting the exact seed price only in the useful direction. -/
theorem nonincident_rim_pivot_seed_pow
    (rim live : Finset Edge) (z : Offer) (hR : live⊆rim) (hL : rim.card≤4)
    (hChord : ∃ c∈faceEdges z,c∉rim)
    (p : ℝ) (hp : 0≤p) (hp₁ : p≤1) :
    p^((live∪faceEdges z).card+1)≤p^(live.card+2) := by
  apply pow_le_pow_of_le_one hp hp₁
  have h := (nonincident_rim_pivot_seed_card rim live z hR hL hChord).1
  omega


/-- Select the unique pivot edge opposite the internal endpoint of the
nonincident requested edge. The resulting pair shares no vertex. -/
def oppositePivotEdge (z : Offer) (v : ℕ) : Edge :=
  if v=z.a then (z.b,z.c) else if v=z.b then (z.a,z.c) else (z.a,z.b)

theorem opposite_pivot_edge_excludes_attachment
    (z : Offer) {v y : ℕ} (hv : v∈faceVerts z) (hy : y∉faceVerts z) :
    let f := oppositePivotEdge z v
    f∈faceEdges z ∧ ({v,y,f.1,f.2}:Finset ℕ).card=4 := by
  classical
  have hab : z.a≠z.b := z.ab.ne
  have hbc : z.b≠z.c := z.bc.ne
  have hac : z.a≠z.c := (z.ab.trans z.bc).ne
  have hyA : y≠z.a := fun H=>hy (by simp [faceVerts,H])
  have hyB : y≠z.b := fun H=>hy (by simp [faceVerts,H])
  have hyC : y≠z.c := fun H=>hy (by simp [faceVerts,H])
  rcases (show v=z.a ∨ v=z.b ∨ v=z.c by simpa [faceVerts] using hv) with rfl|rfl|rfl <;>
    simp only [oppositePivotEdge,if_pos,if_neg,hab,hab.symm,hac,hac.symm,hbc,hbc.symm] <;>
    constructor <;>
    first
    | solve | simp [faceEdges,Offer.edges]
    | rw [Finset.card_insert_of_not_mem (by simp [hab,hab.symm,hac,hac.symm,hbc,hbc.symm,hyA,hyA.symm,hyB,hyB.symm,hyC,hyC.symm])]
      rw [Finset.card_insert_of_not_mem (by simp [hyA,hyB,hyC])]
      rw [Finset.card_insert_of_not_mem (by simp [hab,hac,hbc]),Finset.card_singleton]

/-- Certify either orientation of the requested rim. -/
theorem opposite_pivot_edge_four_roots
    (z : Offer) (e : Edge) (v y : ℕ)
    (hv : v∈faceVerts z) (hy : y∉faceVerts z)
    (he : e=(v,y) ∨ e=(y,v)) :
    let f := oppositePivotEdge z v
    f∈faceEdges z ∧ ({e.1,e.2,f.1,f.2}:Finset ℕ).card=4 := by
  have H := opposite_pivot_edge_excludes_attachment z hv hy
  rcases he with rfl|rfl
  · exact H
  · simpa only [Finset.insert_comm y v] using H

#print axioms nonincident_rim_pivot_seed_pow
#print axioms opposite_pivot_edge_four_roots
end
end JSP960.TrueFourCycle

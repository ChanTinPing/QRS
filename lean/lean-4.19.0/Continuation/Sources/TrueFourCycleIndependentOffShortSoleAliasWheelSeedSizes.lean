module

public import TrueFourCycleIndependentOffShortSoleAliasRimTemplatePath
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offShortAliasWheelSeed (x a b : ℕ) (L : List ℕ) : Finset Edge :=
  let R := a::L++[b]
  insert (edge a b) (offShortAliasRimPathEdges R) ∪ R.toFinset.image (edge x)

def offShortAliasExtendedWheelSeed (x a b z : ℕ) (L : List ℕ) : Finset Edge :=
  insert (edge x z) (insert (edge a z) (offShortAliasWheelSeed x a b L))

theorem off_short_alias_wheel_seed_size
    (x a b : ℕ) (L : List ℕ) (hL : 0<L.length)
    (hN : (a::L++[b]).Nodup) (hX : x∉a::L++[b]) :
    (offShortAliasWheelSeed x a b L).card=2*(a::L++[b]).length := by
  let R := a::L++[b]
  let P := insert (edge a b) (offShortAliasRimPathEdges R)
  let S := R.toFinset.image (edge x)
  have hP : P.card=R.length := by
    unfold P
    rw [Finset.card_insert_of_not_mem (off_short_alias_closing_not_path a b L hL hN),
      off_short_alias_nodup_path_card R hN]
    simp [R]
  have hS : S.card=R.length := by
    unfold S
    rw [Finset.card_image_of_injective]
    · exact List.toFinset_card_of_nodup hN
    · intro u v h
      rcases edge_eq_iff.mp h with h|h
      · exact h.2
      · exact h.2.trans h.1
  have hSep : Disjoint P S := by
    apply Finset.disjoint_left.mpr
    intro e hA hB
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hB
    rcases Finset.mem_insert.mp hA with h|h
    · rcases edge_eq_iff.mp h with h|h
      · exact hX (h.1.symm ▸ List.mem_cons_self)
      · have hb : b∈R := List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))
        exact hX (h.1.symm ▸ hb)
    · have hV := off_short_alias_rim_path_edge_vertices R _ h
      rcases le_total x u with h|h
      · rw [edge_of_le h] at hV
        exact hX hV.1
      · rw [edge_comm x u,edge_of_le h] at hV
        exact hX hV.2
  change (P∪S).card=_
  rw [Finset.card_union_of_disjoint hSep,hP,hS]
  exact (two_mul R.length).symm

theorem off_short_alias_extended_wheel_seed_size
    (x a b z : ℕ) (L : List ℕ) (hL : 0<L.length)
    (hN : (a::L++[b]).Nodup) (hX : x∉a::L++[b])
    (hZ : z∉a::L++[b]) (hzx : z≠x) :
    (offShortAliasExtendedWheelSeed x a b z L).card=2*((a::L++[b]).length+1) := by
  let R := a::L++[b]
  have hV (e : Edge) (he : e∈offShortAliasWheelSeed x a b L) :
      (e.1=x ∨ e.1∈R) ∧ (e.2=x ∨ e.2∈R) := by
    rcases Finset.mem_union.mp he with he|he
    · rcases Finset.mem_insert.mp he with rfl|he
      · rcases le_total a b with h|h
        · simp [edge,min_eq_left h,max_eq_right h,R]
        · simp [edge,min_eq_right h,max_eq_left h,R]
      · obtain ⟨ha,hb⟩ := off_short_alias_rim_path_edge_vertices R e he
        exact ⟨Or.inr ha,Or.inr hb⟩
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      have hu' : u∈R := List.mem_toFinset.mp hu
      rcases le_total x u with h|h
      · rw [edge_of_le h]
        exact ⟨Or.inl rfl,Or.inr hu'⟩
      · rw [edge_comm x u,edge_of_le h]
        exact ⟨Or.inr hu',Or.inl rfl⟩
  have hNew (v : ℕ) : edge v z∉offShortAliasWheelSeed x a b L := by
    intro h
    obtain ⟨h₁,h₂⟩ := hV _ h
    rcases le_total v z with h|h
    · have hz : z=x∨z∈R := by simpa [edge,max_eq_right h] using h₂
      exact hz.elim hzx hZ
    · have hz : z=x∨z∈R := by simpa [edge,min_eq_right h] using h₁
      exact hz.elim hzx hZ
  have hNe : edge x z≠edge a z := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hX (h.1.symm ▸ List.mem_cons_self)
    · exact hzx h.1.symm
  unfold offShortAliasExtendedWheelSeed
  rw [Finset.card_insert_of_not_mem (by simp [hNe,hNew]),
    Finset.card_insert_of_not_mem (hNew _),off_short_alias_wheel_seed_size x a b L hL hN hX]
  omega

end
end JSP960.TrueFourCycle

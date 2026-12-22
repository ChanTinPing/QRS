module

public import TrueFourCycleTriangleSeed
@[expose] public section

/-! Local first-extra geometry for the rooted three-colour comparison.
The only input about an ordinary branch is its explicit tagged
adjacency invariant. The conclusions do not presume clocks for the
common physical extra or any Gaussian error estimate. -/
namespace JSP960.TrueFourCycle
open Set
noncomputable section

structure OrdinaryColourGeometry (V K : Type*) [DecidableEq V] where
  Adj : V → V → Prop
  symm : Std.Symm Adj
  seeds : Finset V
  colour : V → Option K
  ends : K → Finset V
  seed_none : ∀ x, x ∈ seeds ↔ colour x = none
  ends_subset : ∀ k, ends k ⊆ seeds
  ends_card : ∀ k, (ends k).card = 2
  ends_inj : Function.Injective ends
  seed_complete : ∀ a ∈ seeds, ∀ b ∈ seeds, a ≠ b → Adj a b
  branch_rule : ∀ x y k, Adj x y → colour x = some k →
    colour y = some k ∨ colour y = none ∧ y ∈ ends k

namespace OrdinaryColourGeometry
variable {V K : Type*} [DecidableEq V] (G : OrdinaryColourGeometry V K)

/-- Distinct seed colours cannot share two seed endpoints. -/
theorem ends_inter_card {k j : K} (h : k ≠ j) :
    (G.ends k ∩ G.ends j).card ≤ 1 := by
  classical
  by_contra! hC
  have hL : G.ends k ∩ G.ends j = G.ends k :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      rw [G.ends_card]
      omega)
  have hR : G.ends k ∩ G.ends j = G.ends j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
      rw [G.ends_card]
      omega)
  exact h (G.ends_inj (hL.symm.trans hR))

/-- If the one added edge joins ordinary labels of distinct colours,
every ordinary common neighbor lies at their unique possible shared
seed endpoint. It cannot have either outside colour. -/
theorem cross_colours_common_neighbour {x y z : V} {k j : K}
    (hx : G.colour x = some k) (hy : G.colour y = some j) (h : k ≠ j)
    (hzx : G.Adj x z) (hzy : G.Adj y z) :
    G.colour z = none ∧ z ∈ G.ends k ∧ z ∈ G.ends j := by
  rcases G.branch_rule x z k hzx hx with h₁ | h₁ <;>
    rcases G.branch_rule y z j hzy hy with h₂ | h₂
  · exact (h (Option.some.inj (h₁.symm.trans h₂))).elim
  · exact (Option.some_ne_none k (h₁.symm.trans h₂.1)).elim
  · exact (Option.some_ne_none j (h₂.symm.trans h₁.1)).elim
  · exact ⟨h₁.1,h₁.2,h₂.2⟩

theorem cross_colours_candidate_count {x y : V} {k j : K}
    (hx : G.colour x = some k) (hy : G.colour y = some j) (h : k ≠ j)
    (A : Finset V) (hA : ∀ z ∈ A, G.Adj x z ∧ G.Adj y z) : A.card ≤ 1 := by
  classical
  refine (Finset.card_le_card (s:=A) (t:=G.ends k ∩ G.ends j) ?_).trans (G.ends_inter_card h)
  intro z hz
  obtain ⟨_,h₁,h₂⟩ := G.cross_colours_common_neighbour hx hy h (hA z hz).1 (hA z hz).2
  exact Finset.mem_inter.mpr ⟨h₁,h₂⟩

/-- A first extra from one outside colour to the third seed label can
close triangles only through the one or two endpoints of that colour.
Ordinary vertices of the same colour are disallowed by the seed rule. -/
theorem third_seed_can_only_close_through_own_endpoints {x z v : V} {k : K}
    (hx : G.colour x = some k) (hz : G.colour z = none)
    (hn : z ∉ G.ends k) (h₁ : G.Adj x v) (h₂ : G.Adj z v) :
    v ∈ G.ends k := by
  rcases G.branch_rule x v k h₁ hx with h | h
  · rcases G.branch_rule v z k (G.symm.symm _ _ h₂) h with h' | h'
    · exact (Option.some_ne_none k (h'.symm.trans hz)).elim
    · exact (hn h'.2).elim
  · exact h.2

/-- With two distinct ordinary common neighbors, the four labels really
form the missing-extra K4: the five named old adjacencies are forced.
The added edge is (outside vertex, third seed). -/
theorem third_seed_two_closures_force_missing_edge_K4
    {x z u v : V} {k : K}
    (hx : G.colour x = some k) (hz : G.colour z = none)
    (hn : z ∉ G.ends k) (hDiff : u ≠ v)
    (hxu : G.Adj x u) (hxv : G.Adj x v)
    (hzu : G.Adj z u) (hzv : G.Adj z v) :
    u ∈ G.ends k ∧ v ∈ G.ends k ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ G.Adj u v := by
  have hu := G.third_seed_can_only_close_through_own_endpoints hx hz hn hxu hzu
  have hv := G.third_seed_can_only_close_through_own_endpoints hx hz hn hxv hzv
  have hu' := G.ends_subset k hu
  have hv' := G.ends_subset k hv
  have x_not_seed (y : V) (hy : G.colour y = none) : x ≠ y := fun he =>
    Option.some_ne_none k (hx.symm.trans (he.symm ▸ hy))
  exact ⟨hu,hv,x_not_seed z hz,x_not_seed u ((G.seed_none u).mp hu'),
    x_not_seed v ((G.seed_none v).mp hv'),
    fun he => hn (he.symm ▸ hu),fun he => hn (he.symm ▸ hv),
    G.seed_complete u hu' v hv' hDiff⟩

end OrdinaryColourGeometry
end
end JSP960.TrueFourCycle

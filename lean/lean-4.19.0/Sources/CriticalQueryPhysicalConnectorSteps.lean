module

public import CriticalQueryHostConnectorPerron
public import CriticalQueryOrderedSiblingPrefix
@[expose] public section

/-! The elementary physical updates accepted by the reduced stencil
plan: choose a uniform unseen root, or a uniform fresh neighbor
after deleting already used siblings. These are conditional on the
actual realized prefix labels, not annealed independent draws. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_lift_root_atom_bound (U : Finset V) (hU : U.Nonempty)
    (hRoom : (Fintype.card V:ℝ)≤2*(U.card:ℝ)) (x : V) :
    (uniformRootLaw U hU).mass x≤2/(Fintype.card V:ℝ) := by
  have hCard : (0:ℝ)<U.card := by exact_mod_cast card_pos.mpr hU
  let : Nonempty V := ⟨x⟩
  have hAll : (0:ℝ)<Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card V)
  change (if x∈U then 1/(U.card:ℝ) else 0)≤_
  split
  · exact (div_le_div_iff₀ hCard hAll).mpr (by simpa using hRoom)
  · positivity

theorem physical_lift_sibling_connector_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (hNonempty : ∀ x,(neighbors G x).Nonempty)
    (x y : V) (B : Finset V) (hSub : B⊆neighbors G x) (j : ℕ)
    (a : Path (Option V) j) (ha : orderedDrawAdmissible B j a)
    (hF : (B\drawnOrderFinset j a).Nonempty)
    (hRoom : (neighbors G x).card≤2*(B\drawnOrderFinset j a).card)
    (κ : ℝ) (hκ : 0<κ) (s : ℕ) :
    pathMean (uniformRootLaw (B\drawnOrderFinset j a) hF)
      (connectorPotential (ordinaryNeighborLaw G hNonempty) y 2 κ s) ≤
      connectorPotential (ordinaryNeighborLaw G hNonempty) y 2 κ (s+1) x := by
  apply connector_potential_one_step _ _ _ _ _ _ (by norm_num) hκ
  apply physical_ordered_next_child_dominated _ B hSub j a ha hF (hNonempty x) _ rfl _ (by norm_num)
  apply (div_le_iff₀ (show (0:ℝ)<(B\drawnOrderFinset j a).card by exact_mod_cast card_pos.mpr hF)).mpr
  exact_mod_cast hRoom

theorem physical_lift_neighbor_atom_zero_if_not_adjacent
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (B : Finset V) (hB : B.Nonempty) (hSub : B⊆neighbors G x)
    (hNo : ¬G.Adj x y) : (uniformRootLaw B hB).mass y=0 := by
  change (if y∈B then 1/(B.card:ℝ) else 0)=0
  apply ite_eq_right
  intro hy
  exact hNo (mem_filter.mp (hSub hy)).2

#print axioms physical_lift_sibling_connector_step
end
end JSP960.CriticalQuery.FixedSample


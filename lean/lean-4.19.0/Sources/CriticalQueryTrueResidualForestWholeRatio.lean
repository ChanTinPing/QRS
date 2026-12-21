module

public import CriticalQueryTrueResidualForestWholeCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem ForestShape.edges_le_mass (t : ForestShape) : t.edges≤t.mass :=
  Nat.sub_le _ _

theorem ForestShape.width_eq_mass_sub_edges (t : ForestShape) : t.width=t.mass-t.edges := by
  have h := t.width_le_mass
  unfold ForestShape.edges
  omega

/-- Physical same-exterior scale comparison for two local forest shapes.
The actual induced map counts, not arbitrary message normalizers, enter
the odds-normalized likelihoods. -/
theorem forest_whole_induced_ratio (H : Finset X) (G : SimpleGraph X)
    (D q C : ℝ) (t₁ t₂ : ForestShape) (hsize : t₂.mass=t₁.mass)
    (hN : 0<(H.card:ℝ)) (hD : 0<D) (hq : 0<q) (hC : 0<C)
    (z₁ z₂ : ℝ)
    (h₁ : 0<forestInducedCount H G t₁ none ∅ ∧
      |Real.log (forestInducedCount H G t₁ none ∅ / forestWholeScale (H.card:ℝ) D t₁)|≤z₁)
    (h₂ : 0<forestInducedCount H G t₂ none ∅ ∧
      |Real.log (forestInducedCount H G t₂ none ∅ / forestWholeScale (H.card:ℝ) D t₂)|≤z₂) :
    |Real.log ((C*forestInducedCount H G t₂ none ∅/q^t₂.edges) /
      (C*forestInducedCount H G t₁ none ∅/q^t₁.edges))|≤
      z₁+z₂+|((t₂.edges:ℝ)-t₁.edges)| *|Real.log (D/((H.card:ℝ)*q))| := by
  let N := (H.card:ℝ)
  let A := fun t=>forestInducedCount H G t none ∅
  let s := fun t=>A t/forestWholeScale N D t
  have hs₁ : 0<s t₁ := div_pos h₁.1 (by unfold forestWholeScale; positivity)
  have hs₂ : 0<s t₂ := div_pos h₂.1 (by unfold forestWholeScale; positivity)
  have HE := forest_shared_ratio_log_bound N D q C (s t₁) (s t₂) t₁.mass t₁.edges t₂.edges hN hD hq hC
    hs₁ hs₂ t₁.edges_le_mass (t₂.edges_le_mass.trans_eq hsize) z₁ z₂ h₁.2 h₂.2
  have he : ∀ t,t.mass=t₁.mass → N^(t₁.mass-t.edges)*D^t.edges*s t=A t := by
    intro t ht
    dsimp only [s]
    rw [←ht,←t.width_eq_mass_sub_edges]
    change forestWholeScale N D t*(A t/forestWholeScale N D t)=_
    exact mul_div_cancel₀ _ (show forestWholeScale N D t≠0 from by unfold forestWholeScale; positivity)
  have hMul : ∀ t,t.mass=t₁.mass → C*N^(t₁.mass-t.edges)*D^t.edges*s t=C*A t := by
    intro t ht
    rw [←he t ht]
    ring
  dsimp only at HE
  rw [hMul t₂ hsize,hMul t₁ rfl] at HE
  exact HE

end
end JSP960.CriticalQuery.FixedSample

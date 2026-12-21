module

public import TrueFourCycleEffectivePhysicalStarCompression
public import BookPrivateCavityPhysicalWheelTrace
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem effective_physical_link_nonneg (g : Graph) (u : GraphVertex g) {D : ℝ}
    (hD : 0≤D) (i j : effectivePhysicalSpoke g u) :
    0≤effectivePhysicalLink g u D i j := by
  unfold effectivePhysicalLink
  split <;> positivity

theorem effective_physical_link_symmetric (g : Graph) (u : GraphVertex g) (D : ℝ)
    (i j : effectivePhysicalSpoke g u) :
    effectivePhysicalLink g u D i j = effectivePhysicalLink g u D j i := by
  unfold effectivePhysicalLink
  rw [edge_comm (offEndpoint u.1 i.1.1) (offEndpoint u.1 j.1.1)]
  by_cases h : offEndpoint u.1 i.1.1 = offEndpoint u.1 j.1.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem effective_physical_link_rows {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N)
    (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0≤D) (u : GraphVertex g) :
    (∀ i, ∑ j,effectivePhysicalLink g u D i j≤Δ*D⁻¹) ∧
    (∀ j, ∑ i,effectivePhysicalLink g u D i j≤Δ*D⁻¹) := by
  classical
  have hRow (i : effectivePhysicalSpoke g u) : ∑ j,effectivePhysicalLink g u D i j≤Δ*D⁻¹ := by
    let p (j : effectivePhysicalSpoke g u) := linkRelation g os hw u i.1 j.1
    have hh (j : effectivePhysicalSpoke g u) : effectivePhysicalLink g u D i j =
        if p j then D⁻¹ else 0 := by
      rw [←effective_physical_link_on_spokes g os hw hpool hsorted D u i j,
        physicalLink_entry]
    have hcard : Fintype.card {j // p j}≤Δ := by
      let emb : {j // p j} → {j // linkRelation g os hw u i.1 j} :=
        fun j=>⟨j.1.1,j.2⟩
      have hInj : Function.Injective emb := by
        intro a b h
        have hh : a.1.1=b.1.1 := congrArg
          (fun j : {j // linkRelation g os hw u i.1 j} => j.1) h
        exact Subtype.ext (Subtype.ext hh)
      exact (Fintype.card_le_of_injective emb hInj).trans
        (physical_link_degree_bound os hw hpool hsorted hN u hΔ i.1)
    simp_rw [hh]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←Fintype.card_subtype]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (inv_nonneg.mpr hD)
  refine ⟨hRow,fun j => ?_⟩
  simp_rw [fun i=>effective_physical_link_symmetric g u D i j]
  exact hRow j

#print axioms effective_physical_link_rows
end
end JSP960.TrueFourCycle

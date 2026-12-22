module

public import TrueFourCycleEffectivePhysicalWeightedLink
public import TrueFourCycleEffectivePhysicalLinkRows
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem effective_weighted_link_entry_abs {I : Type*} (B : Matrix I I ℝ) (x y : I→I→ℝ)
    {ε : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) (i j : I) (hB : 0≤B i j)
    (hx : |x i j-1|≤ε) (hy : |y i j-1|≤ε) :
    |effectiveWeightedLink B x y i j|≤(1+3*ε)*B i j := by
  have hxy := directed_tail_two_profile_relative hε hε₁ hx hy
  have hh : |x i j*y i j|≤1+3*ε := by
    calc
      _ = |1+(x i j*y i j-1)| := by congr 1; ring
      _ ≤ |(1:ℝ)|+|x i j*y i j-1| := abs_add_le _ _
      _ ≤ _ := by simpa only [abs_one] using add_le_add_right hxy 1
  rw [effectiveWeightedLink, mul_assoc,abs_mul,abs_of_nonneg hB,mul_comm (B i j)]
  exact mul_le_mul_of_nonneg_right hh hB

theorem effective_physical_weighted_bounds {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N)
    (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g)
    (x y : effectivePhysicalSpoke g u → effectivePhysicalSpoke g u → ℝ)
    {ε : ℝ} (hε : 0≤ε) (hε₁ : ε≤1)
    (hx : ∀ i j,|x i j-1|≤ε) (hy : ∀ i j,|y i j-1|≤ε) :
    let W := effectiveWeightedLink (effectivePhysicalLink g u D) x y
    (∀ i, rowAbs W i ≤ (1+3*ε)*(Δ*D⁻¹)) ∧
    (∀ j, columnAbs W j ≤ (1+3*ε)*(Δ*D⁻¹)) ∧
    ‖effectiveMatrixCLM (I := effectivePhysicalSpoke g u) (W-flatLinkMatrix)‖ ≤
      ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖
      + 3*ε*(Δ*D⁻¹) := by
  dsimp only
  obtain ⟨hR,hC⟩ := effective_physical_link_rows g os hw hpool hsorted hN hΔ D hD.le u
  have H (i j : effectivePhysicalSpoke g u) :=
    effective_weighted_link_entry_abs (effectivePhysicalLink g u D) x y hε hε₁ i j
      (effective_physical_link_nonneg g u hD.le i j) (hx i j) (hy i j)
  refine ⟨?_,?_,effective_physical_weighted_link_discrepancy g os hw hpool hsorted D hD u
    x y hε hε₁ (by positivity) hR hC hx hy⟩
  · intro i
    unfold rowAbs
    exact (Finset.sum_le_sum (fun j _=>H i j)).trans
      (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hR i) (by positivity))
  · intro j
    unfold columnAbs
    exact (Finset.sum_le_sum (fun i _=>H i j)).trans
      (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hC j) (by positivity))

#print axioms effective_physical_weighted_bounds
end
end JSP960.TrueFourCycle

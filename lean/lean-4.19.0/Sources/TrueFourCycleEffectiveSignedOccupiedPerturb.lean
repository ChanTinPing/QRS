module

public import TrueFourCycleEffectiveSignedPrefixTwoArm
public import TrueFourCycleEffectiveSignedTwoArmDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Perturb the flat early word and the already-summed signed tail
separately. The closing mask still pays its real occupied count. -/
theorem effective_occupied_flat_word_difference (M A A₀ U U₀ : Matrix I I ℝ)
    {d κ P q : ℝ} (hd : 0≤d) (hκ : 0≤κ)
    (hM : ∀ i j,0≤M i j)
    (hA₀ : ∀ i j,|A₀ i j|≤d)
    (hFlat : ∀ i j,|A i j-A₀ i j|≤κ*d)
    (hU : ∀ j,columnAbs U j≤P) (hDiff : ∀ j,columnAbs (U-U₀) j≤q) :
    effectiveOccupiedAbs M (A*U-A₀*U₀)≤
      (∑ i,∑ j,M i j)*(d*(κ*P+q)) := by
  have hEq : A*U-A₀*U₀=(A-A₀)*U+A₀*(U-U₀) := by noncomm_ring
  rw [hEq]
  refine (effective_occupied_abs_add_le M _ _ hM).trans ?_
  unfold effectiveOccupiedAbs
  refine (add_le_add (effective_occupied_closure_after_flat M (A-A₀) U
    (mul_nonneg hκ hd) hM (fun i j=>hFlat i j) hU)
    (effective_occupied_closure_after_flat M A₀ (U-U₀) hd hM hA₀ hDiff)).trans_eq ?_
  ring

theorem effective_occupied_flat_word_difference_actual {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hPool : ∀ a,Eligible g a→a∈os) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBounds : ∀ e∈g.toFinset,e.2<N) (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g)
    (A A₀ U U₀ : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    {d κ P q : ℝ} (hd : 0≤d) (hκ : 0≤κ) (hP : 0≤P) (hq : 0≤q)
    (hA₀ : ∀ i j,|A₀ i j|≤d*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹)
    (hA : ∀ i j,|A i j-A₀ i j|≤(κ*d)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹)
    (hU : ∀ j,columnAbs U j≤P) (hDiff : ∀ j,columnAbs (U-U₀) j≤q) :
    let M : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
      fun i j=>D*effectivePhysicalLink g u D i j
    effectiveOccupiedAbs M (A*U-A₀*U₀)≤(Δ:ℝ)*d*(κ*P+q) := by
  intro M
  have hM (i j : effectivePhysicalSpoke g u) : 0≤M i j :=
    mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le i j)
  have hEq : A*U-A₀*U₀=(A-A₀)*U+A₀*(U-U₀) := by noncomm_ring
  rw [hEq]
  refine (effective_occupied_abs_add_le M _ _ hM).trans ?_
  unfold effectiveOccupiedAbs
  refine (add_le_add
    (effective_actual_occupied_closure_after_flat g os hw hPool hSort hBounds hΔ D hD u (A-A₀) U
      (mul_nonneg hκ hd) hP (fun i j=>hA i j) hU)
    (effective_actual_occupied_closure_after_flat g os hw hPool hSort hBounds hΔ D hD u A₀ (U-U₀)
      hd hq hA₀ hDiff)).trans_eq ?_
  ring

#print axioms effective_occupied_flat_word_difference_actual
end
end JSP960.TrueFourCycle

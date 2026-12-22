module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareRepeat
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory Matrix
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 8000000 in
/-- Converted phase terms with a uniform fixed-word envelope are
charged through the actual bare repeat event. Missing rims or
missing close contribute zero. Each occupied ordinary move is
D^-1, so a coefficient S·D^-L uses precisely the normalized
bare repeat budget, with no extra cost per vertex. -/
theorem effective_proxy_actual_bare_repeat_term_charge
    {g : Graph} (u : GraphVertex g) {D : ℝ} (hD : 0<D) (L : ℕ)
    (f : (Fin (L+1)→effectivePhysicalSpoke g u)→ℝ)
    (S R : ℝ) (hS : 0≤S)
    (hF : ∀ x,|f x|≤S*(D⁻¹)^L)
    (hZero : ∀ x,(∃ j : Fin L,effectivePhysicalLink g u D (x j.castSucc) (x j.succ)=0)→f x=0) :
    let I := effectivePhysicalSpoke g u
    let A := effectivePhysicalLink g u D
    (∑ x : I,∑ y : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x y else 0)≤R →
    (∑ x : I,∑ y : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*|f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)| else 0) ≤ S*R := by
  classical
  intro I A hRepeat
  have hB (x y : I) : A x y=0 ∨ A x y=D⁻¹ := by
    unfold A effectivePhysicalLink
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hf (x : I) (y : Fin L→I) :
      |f (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)|≤S*effectiveProxyStaticWordWeight A x y := by
    have hWO : 0≤effectiveProxyStaticWordWeight A x y := by
      unfold effectiveProxyStaticWordWeight
      apply prod_nonneg
      intro j _
      unfold effectiveWalkStep
      dsimp only
      rcases hB ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) j.castSucc) (y j) with h|h
      · exact le_of_eq h.symm
      · rw [h];positivity
    by_cases hw : ∀ j : Fin L,A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) j.castSucc) ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) j.succ)≠0
    · have he (j : Fin L) : effectiveWalkStep (fun _=>A) x y j 0=D⁻¹ := by
        change A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) j.castSucc) (y j)=_
        exact (hB _ _).resolve_left (by simpa using hw j)
      have hW : effectiveProxyStaticWordWeight A x y=(D⁻¹)^L := by
        unfold effectiveProxyStaticWordWeight
        simp only [he,prod_const,card_univ,Fintype.card_fin]
      rw [hW]
      exact hF _
    · obtain ⟨j,hj⟩ := not_forall.mp hw
      rw [hZero _ ⟨j,not_ne_iff.mp hj⟩,abs_zero]
      exact mul_nonneg hS hWO
  calc
    _ ≤ ∑ x : I,∑ y : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) then
        S*((D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x y) else 0 := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases H : ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y)
      · simp only [ite_eq_left H]
        have hA : 0≤A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x := by
          rcases hB ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x with h|h
          · exact le_of_eq h.symm
          · rw [h]; positivity
        exact (mul_le_mul_of_nonneg_left (hf x y) (mul_nonneg hD.le hA)).trans_eq (by ring)
      · simp only [ite_eq_right H,le_refl]
    _ ≤ _ := by
      have h (x : I) (y : Fin L→I) :
          (if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) then
              S*((D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x y) else 0) =
          S*(if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) then
              (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x y) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x y else 0) := by
        by_cases H : ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x y) <;> simp [H]
      simp only [h,←mul_sum]
      exact mul_le_mul_of_nonneg_left hRepeat hS

#print axioms effective_proxy_actual_bare_repeat_term_charge
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectivePathOppositeOrder
public import TrueFourCycleEffectivePathCovariance
@[expose] public section

/-! Omit every unread physical coordinate under the actual separated
effective product, even when the lifetime laws are heterogeneous.
This upgrades the disjoint-union factorization to the *same* full
path law in which all signed probe monomials are integrated. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

theorem effective_finite_tape_marginal_integral
    {ι : Type*} [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {small big : Finset ι}
    (h : small ⊆ big) (f : (small → ℝ) → ℝ) :
    (∫ x : big → ℝ, f (fun i : small => x ⟨i.val,h i.property⟩)
      ∂Measure.pi (fun i : big => μ i.val)) =
      ∫ y : small → ℝ, f y ∂Measure.pi (fun i : small => μ i.val) := by
  let p : big → Prop := fun i => i.val ∈ small
  let : DecidablePred p := fun i => inferInstanceAs (Decidable (i.val ∈ small))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : big => ℝ) p
  let c : small ≃ Subtype p :=
    { toFun := fun i => ⟨⟨i.val,h i.property⟩,i.property⟩
      invFun := fun i => ⟨i.val.val,i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cc := MeasurableEquiv.piCongrLeft (fun _ : small => ℝ) c.symm
  have he := measurePreserving_piEquivPiSubtypeProd (fun (i : big) => μ i.val) p
  have hc := measurePreserving_piCongrLeft (fun (i : small) => μ i.val) c.symm
  have hfst (x : big → ℝ) : cc (e x).1 =
      (fun i : small => x ⟨i.val,h i.property⟩) := by
    funext i
    have hh := Equiv.piCongrLeft_apply_apply (fun _ : small => ℝ) c.symm (e x).1 (c i)
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  simp_rw [← hfst]
  change (∫ x : big → ℝ, (fun z => f (cc z.1)) (e x)
    ∂Measure.pi (fun i : big => μ i.val)) = _
  rw [he.integral_comp' (fun z => f (cc z.1))]
  have hmul :
      (∫ z, f (cc z.1) ∂(Measure.pi (fun i : Subtype p => μ i.val.val)).prod
        (Measure.pi (fun i : {i // ¬p i} => μ i.val.val))) =
      ∫ a, f (cc a) ∂Measure.pi (fun i : Subtype p => μ i.val.val) := by
    simpa only [mul_one,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_prod_mul (μ := Measure.pi (fun i : Subtype p => μ i.val.val))
        (ν := Measure.pi (fun i : {i // ¬p i} => μ i.val.val))
        (fun a => f (cc a)) (fun _ => (1:ℝ)))
  rw [hmul]
  exact hc.integral_comp' f

theorem effective_path_full_tape_disjoint_covariance
    {L k l : ℕ} (h : k+l < L) (s t : ℝ)
    (μ : EffectivePathKey → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : Finset EffectivePathKey) (hL : effectiveLeftReadRange k ⊆ Z)
    (hR : effectiveRightReadRange L l ⊆ Z) :
    effectiveReadCov (Measure.pi (fun i : Z => μ i.val))
      (fun x => effectiveLeftTerm L k s (extendEffectiveKeyRead Z x))
      (fun x => effectiveRightTerm L l t (extendEffectiveKeyRead Z x)) = 0 := by
  let A := effectiveLeftReadRange k
  let B := effectiveRightReadRange L l
  let U := A ∪ B
  have hU : U ⊆ Z := Finset.union_subset hL hR
  have transfer {D : Finset EffectivePathKey} (hD : D ⊆ Z) (x : Z → ℝ) :
      ∀ i ∈ D, extendEffectiveKeyRead Z x i =
        extendEffectiveKeyRead D (fun j : D => x ⟨j.val,hD j.property⟩) i := by
    intro i hi
    simp only [extendEffectiveKeyRead,dite_eq_left hi,dite_eq_left (hD hi)]
  have left (x : Z → ℝ) : effectiveLeftTerm L k s (extendEffectiveKeyRead Z x) =
      effectiveLeftTerm L k s (extendEffectiveKeyRead A (fun j : A => x ⟨j.val,hL j.property⟩)) :=
    effectiveLeftTerm_determined s (transfer hL x)
  have right (x : Z → ℝ) : effectiveRightTerm L l t (extendEffectiveKeyRead Z x) =
      effectiveRightTerm L l t (extendEffectiveKeyRead B (fun j : B => x ⟨j.val,hR j.property⟩)) :=
    effectiveRightTerm_determined t (transfer hR x)
  have joint (x : Z → ℝ) :
      effectiveLeftTerm L k s (extendEffectiveKeyRead Z x) *
        effectiveRightTerm L l t (extendEffectiveKeyRead Z x) =
      let y : U → ℝ := fun j => x ⟨j.val,hU j.property⟩
      effectiveLeftTerm L k s (extendEffectiveKeyRead U y) *
        effectiveRightTerm L l t (extendEffectiveKeyRead U y) := by
    dsimp only
    rw [effectiveLeftTerm_determined s (fun i hi => transfer hU x i (Finset.mem_union_left B hi)),
      effectiveRightTerm_determined t (fun i hi => transfer hU x i (Finset.mem_union_right A hi))]
  unfold effectiveReadCov
  rw [integral_congr_ae (Filter.Eventually.of_forall joint),
    integral_congr_ae (Filter.Eventually.of_forall left),
    integral_congr_ae (Filter.Eventually.of_forall right)]
  rw [effective_finite_tape_marginal_integral μ hU (fun y =>
        effectiveLeftTerm L k s (extendEffectiveKeyRead U y)*
        effectiveRightTerm L l t (extendEffectiveKeyRead U y)),
    effective_finite_tape_marginal_integral μ hL (fun y =>
        effectiveLeftTerm L k s (extendEffectiveKeyRead A y)),
    effective_finite_tape_marginal_integral μ hR (fun y =>
        effectiveRightTerm L l t (extendEffectiveKeyRead B y)),
    effective_concrete_disjoint_factorization h s t μ,sub_self]

end
end JSP960.TrueFourCycle

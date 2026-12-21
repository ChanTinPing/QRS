module

public import TrueFourCycleCovarianceTelescope
public import TrueFourCycleMarginalEquation
@[expose] public section

/-! Actual three-root connected moment, with the two active and one
passive pattern used in the marked transference proof. All statements
hold at different root horizons; only the geometric estimate of the
nonmatching marked histories is still absent. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def rootTripleConnected {d : ℕ} (μ : Measure ℝ) (F G H : (Fin d → ℝ) → ℝ) : ℝ :=
  rootMean μ (fun x => F x*G x*H x) - rootMean μ F * rootMean μ G * rootMean μ H

theorem rootTripleConnected_eq_cov {d : ℕ} (μ : Measure ℝ) (F G H : (Fin d → ℝ) → ℝ) :
    rootTripleConnected μ F G H =
      rootCov μ F (fun y => G y*H y) + rootMean μ F * rootCov μ G H := by
  have he : (fun y => F y * (G y * H y)) = (fun x => F x * G x * H x) := by
    funext y
    ring
  unfold rootTripleConnected rootCov
  rw [he]
  ring

def activePassiveBrace {d : ℕ} (i : Fin d) (F G H : (Fin d → ℝ) → ℝ)
    (x : RawTwoTape d) : ℝ :=
  leftDiff i F x *
    (pivotDiff i G x * H (hybrid x (i.val+1)) + G (hybrid x i.val) * pivotDiff i H x)

def independentPassiveBrace {d : ℕ} (i : Fin d) (F G H : (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × RawTwoTape d) : ℝ :=
  F x.1 * (leftDiff i G x.2 * pivotDiff i H x.2)

/-- Two replicas suffice for the first two-active term. The last term
uses a genuinely independent third array for the passive root F. The
precise choice of plus/minus replica in the first brace is pathwise. -/
theorem rootTripleConnected_eq_pivots {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F G H : (Fin d → ℝ) → ℝ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (bf : ∀ x, |F x| ≤ 1) (bg : ∀ x, |G x| ≤ 1) (bh : ∀ x, |H x| ≤ 1) :
    rootTripleConnected μ F G H =
      (1/2:ℝ) * ∑ i : Fin d,
        ((∫ x, activePassiveBrace i F G H x ∂(PriorityClockLaw.clockMeasure μ)) +
          (∫ z, independentPassiveBrace i F G H z ∂
            ((PriorityClockLaw.clockMeasure μ : Measure (Fin d → ℝ)).prod
              (PriorityClockLaw.clockMeasure μ)))) := by
  have hProd (x : Fin d → ℝ) : |G x*H x| ≤ 1 := by
    rw [abs_mul,← one_mul (1:ℝ)]
    exact mul_le_mul (bg _) (bh _) (abs_nonneg _) (by norm_num)
  rw [rootTripleConnected_eq_cov,
    rootCov_eq_pivots μ F (fun y => G y*H y) hF (hG.mul hH) zero_le_one bf hProd,
    rootCov_eq_pivots μ G H hG hH zero_le_one bg bh]
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d) μ) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin d × Bool) μ) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  have hFirst (i : Fin d) :
      (∫ x, leftDiff i F x * pivotDiff i (fun y => G y*H y) x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, activePassiveBrace i F G H x ∂(PriorityClockLaw.clockMeasure μ) := by
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      unfold activePassiveBrace
      dsimp only
      rw [pivotDiff_product]))
  have hSecond (i : Fin d) :
      (∫ z, independentPassiveBrace i F G H z ∂
          ((PriorityClockLaw.clockMeasure μ : Measure (Fin d → ℝ)).prod
              (PriorityClockLaw.clockMeasure μ))) =
      rootMean μ F * ∫ x, leftDiff i G x * pivotDiff i H x ∂(PriorityClockLaw.clockMeasure μ) := by
    exact integral_prod_mul F (fun x => leftDiff i G x * pivotDiff i H x)
  simp_rw [hFirst,hSecond,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

def physicalRootFunction {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (e : Edge) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  offSurvival S.toList (rosterClock S (fun u => x (label.symm u))) g e t

theorem measurable_physicalRootFunction {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (e : Edge) (t : ℝ) :
    Measurable (physicalRootFunction label g e t) :=
  (measurable_offSurvival_array S g e t).comp
    (measurable_pi_lambda _ fun u => measurable_pi_apply (label.symm u))

theorem physicalRootFunction_abs_bound {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (e : Edge) (t : ℝ) (x : Fin d → ℝ) :
    |physicalRootFunction label g e t x| ≤ 1 := pind_abs_le_one _

/-- The raw-coordinate theorem specialized to the actual deletion
scanner. Taking the three edges of a disabled T as roots in S\{T}
gives the exact objects in the natural-C4 marked comparison. -/
theorem physicalTripleConnected_eq_pivots {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (a b c : Edge) (t₁ t₂ t₃ : ℝ) :
    let μ := BookPrivateCavity.clockMeasure
    let F := physicalRootFunction label g a t₁
    let G := physicalRootFunction label g b t₂
    let H := physicalRootFunction label g c t₃
    rootTripleConnected μ F G H =
      (1/2:ℝ) * ∑ i : Fin d,
        ((∫ x, activePassiveBrace i F G H x ∂(PriorityClockLaw.clockMeasure μ)) +
          (∫ z, independentPassiveBrace i F G H z ∂
            ((PriorityClockLaw.clockMeasure μ : Measure (Fin d → ℝ)).prod
              (PriorityClockLaw.clockMeasure μ)))) :=
  rootTripleConnected_eq_pivots _
    (physicalRootFunction label g a t₁) (physicalRootFunction label g b t₂)
    (physicalRootFunction label g c t₃)
    (measurable_physicalRootFunction label g a t₁)
    (measurable_physicalRootFunction label g b t₂)
    (measurable_physicalRootFunction label g c t₃)
    (physicalRootFunction_abs_bound label g a t₁)
    (physicalRootFunction_abs_bound label g b t₂)
    (physicalRootFunction_abs_bound label g c t₃)

private theorem pind_and (p q : Prop) : pind (p ∧ q) = pind p * pind q := by
  by_cases h : p <;> by_cases k : q <;> norm_num [pind,h,k]

private theorem phys_reindex_mean {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : (S → ℝ) → ℝ) :
    rootMean μ (fun x => D (fun u => x (label.symm u))) =
      ∫ x, D x ∂(PriorityClockLaw.clockMeasure μ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) label.symm
  have hE : MeasurePreserving E.symm (PriorityClockLaw.clockMeasure (I:=Fin d) μ)
      (PriorityClockLaw.clockMeasure (I:=S) μ) :=
    MeasurePreserving.symm E (measurePreserving_piCongrLeft (fun _ : Fin d => μ) label.symm)
  exact hE.integral_comp E.symm.measurableEmbedding D

theorem physicalRootFunction_mean {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (e : Edge) (t : ℝ) :
    rootMean BookPrivateCavity.clockMeasure (physicalRootFunction label g e t) =
      rawResourceMarginal S g e t :=
  phys_reindex_mean label _ (fun x => offSurvival S.toList (rosterClock S x) g e t)

theorem physicalEligibility_mean_eq_threeRoots {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (T : Offer) (s : ℝ) :
    gateEligibilityMean S g T s =
      rootMean BookPrivateCavity.clockMeasure
        (fun x => physicalRootFunction label g (T.a,T.b) s x *
          physicalRootFunction label g (T.b,T.c) s x *
          physicalRootFunction label g (T.a,T.c) s x) := by
  unfold physicalRootFunction offSurvival
  have hr (x : S → ℝ) : rawGateEligibility S g T s x =
      pind ((T.a,T.b) ∈ (scan g (RemovalTerminalLaw.openedOrder S.toList (rosterClock S x) s)).1) *
      pind ((T.b,T.c) ∈ (scan g (RemovalTerminalLaw.openedOrder S.toList (rosterClock S x) s)).1) *
      pind ((T.a,T.c) ∈ (scan g (RemovalTerminalLaw.openedOrder S.toList (rosterClock S x) s)).1) := by
    unfold rawGateEligibility Eligible
    rw [pind_and,pind_and,mul_assoc]
  unfold gateEligibilityMean
  simp_rw [hr]
  exact (phys_reindex_mean label _ _).symm

/-- Explicit interface from the three-root telescope to the exact
single-gate forcing: after disabling the named type, subtract the
product of the three actual disabled-world marginals from its
simultaneous, same-array eligibility. -/
theorem physicalConnected_forcing_eq_threeRoots {d : ℕ} {S : Finset Offer} {T : Offer}
    (label : Fin d ≃ ↥(S.erase T)) (g : Graph) (s : ℝ) :
    gateEligibilityMean (S.erase T) g T s -
      rawResourceMarginal (S.erase T) g (T.a,T.b) s *
        rawResourceMarginal (S.erase T) g (T.b,T.c) s *
        rawResourceMarginal (S.erase T) g (T.a,T.c) s =
      rootTripleConnected BookPrivateCavity.clockMeasure
        (physicalRootFunction label g (T.a,T.b) s)
        (physicalRootFunction label g (T.b,T.c) s)
        (physicalRootFunction label g (T.a,T.c) s) := by
  rw [physicalEligibility_mean_eq_threeRoots label g T s]
  unfold rootTripleConnected
  rw [physicalRootFunction_mean,physicalRootFunction_mean,physicalRootFunction_mean]

end
end JSP960.TrueFourCycle

module

-- Source only. Both empty-arm boundaries cost n·degree·Q times a logarithm, not n·degree.
public import TrueFourCycleAdjacentOpenShortStaticSameField
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryPhaseSum
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveBoundaryPhaseAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathPassiveRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory intervalIntegral Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Interval Topology
noncomputable section

theorem adjacent_open_sum_empty_boundary_cost (S : Finset ℕ) {U : ℝ} (hU : 0≤U) :
    (∑ p∈S,effectiveProxyRepeatBoundaryPhaseCost p U)≤U*Real.exp U := by
  have hInt (p : ℕ) : IntervalIntegrable
      (fun x : ℝ=>Real.exp x*((U-x)^p/(p.factorial:ℝ))) volume 0 U :=
    (by fun_prop : Continuous (fun x : ℝ=>Real.exp x*((U-x)^p/(p.factorial:ℝ)))).intervalIntegrable _ _
  unfold effectiveProxyRepeatBoundaryPhaseCost
  rw [←intervalIntegral.integral_finset_sum (fun p _=>hInt p)]
  simpa only [Finset.mul_sum] using effective_proxy_positive_boundary_phase_sum S hU

/-- Per fixed genuine start, length summation occurs BEFORE bounding
the integrated one-arm budget. This is not the O(1) per-word upper:
the residual Q is essential in the signed common mass scale. -/
theorem adjacent_open_signed_empty_boundaries_free_start
    (g : Graph) (u : GraphVertex g) (z : effectivePhysicalSpoke g u)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    {D U κ : ℝ} (hD : 0<D) (hU : 0≤U) (hκ : 1≤κ)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (S : Finset ℕ) (hκL : ∀ p∈S,κ^(2*(p+1)+1:ℕ)≤2)
    (hRows : ∀ p∈S,
      let A := effectivePhysicalLink g u D
      (∑ w : Fin (p+1)→effectivePhysicalSpoke g u,
        ∏ j : Fin (p+1),effectiveWalkStep (fun _=>A) z w j 0)≤2) :
    let I := effectivePhysicalSpoke g u
    let ν := fun (p : ℕ) (w : Fin (p+1)→I)=>effectiveLabelPathLifetimes (Fin.cons z w)
      (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    let t := effectiveLinkPhysicalTime D U
    let V p w := effectiveProxySignedSpokePiece (fun _=>clockMeasure) (ν p w) t t
    (∑ p∈S,∑ w,(|V p w 0|+|V p w (Fin.last (p+1))|))≤8*U*Real.exp (-U) := by
  intro I ν t V
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let A := effectivePhysicalLink g u D
  let F (p : ℕ) (w : Fin (p+1)→I) := ∏ j : Fin (p+1),effectiveWalkStep (fun _=>A) z w j 0
  let C (p : ℕ) := 2*Real.exp (-(U+U))*effectiveProxyRepeatBoundaryPhaseCost p U
  have hC (p : ℕ) : 0≤C p := by
    unfold C effectiveProxyRepeatBoundaryPhaseCost
    apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg hU
    intro x hx
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (by positivity))
  have hA (i j : I) : A i j=0∨A i j=D⁻¹ := by
    unfold A effectivePhysicalLink
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hOne (p : ℕ) (hp : p∈S) (w : Fin (p+1)→I) :
      |V p w 0|+|V p w (Fin.last (p+1))|≤(2*C p)*F p w := by
    let μ := fun _ : Fin (p+1)=>clockMeasure
    letI : ∀ i,IsProbabilityMeasure (ν p w i) := by intro i; cases i <;> infer_instance
    have hν := effective_proxy_full_rim_path_calibrated u hD hκ law hQ (Fin.cons z w)
    have h := effective_proxy_repeat_boundary_word_amplitudes (ν p w) hD hU hU hκ (hκL p hp) ht ht hν
    dsimp only at h
    have hNeg (k : Fin (p+1+1)) :
        |V p w k| = |∫ x,effectiveVertexMeetingMarkKernel (show k.val+(p+1-k.val)=p+1 by omega)
          (ν p w) t t x ∂Measure.pi μ| := by
      unfold V effectiveProxySignedSpokePiece
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hLast := hNeg (Fin.last (p+1))
    simp only [Fin.val_last, Nat.sub_self] at hLast
    have h₀ : |V p w 0|≤C p*(D⁻¹)^(p+1) := (hNeg 0).trans_le h.2
    have h₁ : |V p w (Fin.last (p+1))|≤C p*(D⁻¹)^(p+1) :=
      hLast.trans_le h.1
    refine adjacent_open_static_weight_envelope A z w hD hA (mul_nonneg (by norm_num) (hC p))
      ((add_le_add h₀ h₁).trans_eq (by ring)) ?_
    intro hZ
    have hClk := (iid_clock_coordinates_unit (I:=Fin (p+1))).mono (fun _ h i=>(h i).1.le)
    have hM (k l : ℕ) (hk : p+1≤k+l) :
        effectiveProxyProbeProbability μ (ν p w) k l t t=0 :=
      effective_proxy_missing_rim_physical_joint g u hD.ne' law μ hClk t t k l hk (Fin.cons z w) hZ
    have hA₀ : |V p w 0|≤effectiveProxyProbeProbability μ (ν p w) 0 (p+1) t t :=
      (hNeg 0).trans_le (effective_proxy_spoke_core_abs_le_joint (Nat.zero_add (p+1)) μ (ν p w) t t)
    have hA₁ : |V p w (Fin.last (p+1))|≤effectiveProxyProbeProbability μ (ν p w) (p+1) 0 t t :=
      hLast.trans_le
        (effective_proxy_spoke_core_abs_le_joint (Nat.add_zero (p+1)) μ (ν p w) t t)
    rw [hM 0 (p+1) (by omega)] at hA₀
    rw [hM (p+1) 0 (by omega)] at hA₁
    exact add_nonpos hA₀ hA₁
  have hMany (p : ℕ) (hp : p∈S) :
      (∑ w,(|V p w 0|+|V p w (Fin.last (p+1))|))≤4*C p := by
    refine (sum_le_sum (fun w _=>hOne p hp w)).trans ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hRows p hp) (mul_nonneg (by norm_num) (hC p))).trans_eq (by ring)
  have hE : Real.exp (-(U+U))*Real.exp U=Real.exp (-U) := by
    rw [←Real.exp_add]
    congr 1
    ring
  refine (sum_le_sum hMany).trans ?_
  simp only [C,←mul_sum]
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (adjacent_open_sum_empty_boundary_cost S hU) (show 0≤4*(2*Real.exp (-(U+U))) by positivity)).trans_eq ?_
  calc
    _=8*U*(Real.exp (-(U+U))*Real.exp U) := by ring
    _=_ := by rw [hE]

#print axioms adjacent_open_signed_empty_boundaries_free_start
end
end JSP960.TrueFourCycle

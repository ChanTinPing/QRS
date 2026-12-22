module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSlotStarChart
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedChosenCommon
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Convert the grouped raw induced covariance to the literal seed
slots. Unlike a per-word absolute sum, the input matrix already has
the signed sum over all retained lengths and probe sectors in each
entry. Only the one active third-port cap is used at this step. -/
theorem effective_proxy_signed_common_raw_fold
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    {D C : ℝ} (hD : 0<D) (hC : 0≤C)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (S : Finset ℕ) (law : CutEdge g→Measure ℝ) (t : ℝ)
    (hLaw : ∀ e,offLifetimeTail (law e) t≤C) :
    let ρA (j : Fin 2) (_ : T) (i : Fin 3) := effectiveProxyActualActiveOrientation i (decide (j.val=1))
    let ρN (_ : T) (i : Fin 3) := effectiveProxyActualNeutralOrientation i
    let F (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
      ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,
        effectiveProxyPathCovariance (fun _ : Fin (L-2+2)=>clockMeasure)
          (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t t
    let Z := ∑ u : GraphVertex g,effectiveOccupiedAbs
      (fun a b=>D*effectivePhysicalLink g u D a b) (F u)
    ((∑ q : T,∑ i : Fin 3,|∑ j : Fin 2,∑ L∈S,
      effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j) false law t t q i|)≤2*C*Z) ∧
    ((∑ q : T,∑ i : Fin 3,|∑ L∈S,
      effectiveProxySignedChosenCommon g T hw D (L-2) hSort ρN true law t t q i|)≤Z) := by
  classical
  intro ρA ρN F Z
  have hBound (j : Fin 2) :
      (∑ q : T,∑ i : Fin 3,|∑ L∈S,
        effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j) false law t t q i|)≤C*Z := by
    let H (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) := C*F u x y
    have h := effective_proxy_signed_chosen_star_slot_majorant g T hw hD hSort false (ρA j)
      (fun _ i=>effective_proxy_active_orientation_distinguished i _) H
      (fun q i=>∑ L∈S,
        effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j) false law t t q i)
      (fun q i=>by
        let z := effectiveProxySignedSlotStar g T hw (ρA j) D q i
        let m := offLifetimeTail (law (rawProxyPhysicalIncidence g T hw q (ρA j q i 2))) t
        have hm : 0 ≤ m := ENNReal.toReal_nonneg
        have hmc : m≤C := hLaw _
        change |∑ L∈S,effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j)
          false law t t q i|≤|C*F z.1 z.2.1 z.2.2|
        have hEq : (∑ L∈S,effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j)
          false law t t q i)=m*F z.1 z.2.1 z.2.2 := by
          unfold F
          rw [mul_sum]
          exact sum_congr rfl fun L _=>rfl
        rw [hEq,abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right hmc (abs_nonneg _))
    refine h.trans_eq ?_
    unfold Z effectiveOccupiedAbs H
    simp_rw [abs_mul,abs_of_nonneg hC]
    rw [mul_sum]
    refine sum_congr rfl fun u _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun x _=>?_
    rw [mul_sum]
    exact sum_congr rfl fun y _=>by ring
  constructor
  · calc
      _ ≤ (∑ q : T,∑ i : Fin 3,|∑ L∈S,
          effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA 0) false law t t q i|)+
          (∑ q : T,∑ i : Fin 3,|∑ L∈S,
          effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA 1) false law t t q i|) := by
        simp only [Fin.sum_univ_two,←sum_add_distrib]
        refine sum_le_sum fun q _ => sum_le_sum fun i _ => ?_
        rw [sum_add_distrib]
        exact abs_add_le _ _
      _ ≤ C*Z+C*Z := add_le_add (hBound 0) (hBound 1)
      _ = _ := by ring
  · exact effective_proxy_signed_chosen_star_slot_majorant g T hw hD hSort true ρN
      (fun _ i=>effective_proxy_neutral_orientation_distinguished i) F
      (fun q i=>∑ L∈S,effectiveProxySignedChosenCommon g T hw D (L-2) hSort ρN true law t t q i)
      (fun q i=>by
        let z := effectiveProxySignedSlotStar g T hw ρN D q i
        change |∑ L∈S,effectiveProxySignedChosenCommon g T hw D (L-2) hSort ρN
          true law t t q i|≤|F z.1 z.2.1 z.2.2|
        apply le_of_eq
        congr 1
        unfold F
        apply sum_congr rfl
        intro L _
        unfold effectiveProxySignedChosenCommon
        simp only [ite_true,one_mul,z])

#print axioms effective_proxy_signed_common_raw_fold
end
end JSP960.TrueFourCycle

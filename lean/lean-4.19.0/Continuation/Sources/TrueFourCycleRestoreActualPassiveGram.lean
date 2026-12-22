module

public import TrueFourCycleRestoreSingleGateScalar
public import TrueFourCyclePrefixSignedGradientPhysicalRows
public import TrueFourCycleNativeTerminalPhysicalEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section

def restorePassiveStripeRadius (n : ℕ) : ℝ :=
  bflSignedWeight canonicalBFLM 1 0*sharedBFLζ n canonicalBFLM canonicalBFLGamma (lowerCommonSteps n)
    + 2*(n:ℝ)^(-canonicalBFLError)+(n:ℝ)⁻¹

set_option maxHeartbeats 1000000 in
/-- Supplies exactly the pair/row errors of the passive Gram from the physical
    stopped BFL guard, before any restoration statistic is used. -/
theorem restore_actual_passive_row_stripes (n : ℕ) (hn : 12≤n) (G : Graph)
    (hStrip : sharedBFLBeforeStrips n canonicalBFLM canonicalBFLGamma (lowerCommonSteps n) G)
    (hDegree : ¬sharedBFLDegreeBad n canonicalBFLError
      ⟨G,lowerCommonSteps n,fun _=>0,fun _=>0⟩)
    (u v : Fin n) (huv : u≠v) :
    let p := t4CutP n
    let δ := restorePassiveStripeRadius n
    |signedSquare (prefixAdjacency G) u v-(n:ℝ)*p^2|≤δ*(n:ℝ)*p^2 ∧
    |(∑ x,prefixAdjacency G u x)-((n:ℝ)-1)*p|≤δ*(n:ℝ)*p ∧
    |(∑ x,prefixAdjacency G x v)-((n:ℝ)-1)*p|≤δ*(n:ℝ)*p := by
  let i := lowerCommonSteps n
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  let p := t4CutP n
  let N := (n:ℝ)
  let C := bflSignedWeight canonicalBFLM 1 0
  let ζ := sharedBFLζ n canonicalBFLM canonicalBFLGamma i
  let δ := restorePassiveStripeRadius n
  change |signedSquare (prefixAdjacency G) u v-N*p^2|≤δ*N*p^2 ∧
    |(∑ x,prefixAdjacency G u x)-(N-1)*p|≤δ*N*p ∧
    |(∑ x,prefixAdjacency G x v)-(N-1)*p|≤δ*N*p
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hS := ((sharedBFLBeforeStrips_iff n canonicalBFLM canonicalBFLGamma z).mp hStrip).2
  have hOK : CompleteAcceptedAt n i G := hS.1
  obtain ⟨hDup,_,hGeo⟩ := complete_accepted_geometry hOK
  have hCan : Canonical G := fun e he=>(hGeo e he).1
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hn0 : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have hζ : 0<ζ := (sharedBFL_zeta_bound hn (show i≤sharedBFLH n from le_rfl) hMcut).1
  have hC : 0≤C := by unfold C bflSignedWeight; positivity
  have hD : C*ζ≤δ := by
    have hh : 0≤2*(n:ℝ)^(-canonicalBFLError)+(n:ℝ)⁻¹ := by positivity
    change C*ζ≤C*ζ+2*(n:ℝ)^(-canonicalBFLError)+(n:ℝ)⁻¹
    linarith only [hh]
  have hPair := bflRole_actual_pairs_before_exit hM (sharedBFLp n)
    (sharedBFLζ n canonicalBFLM canonicalBFLGamma) z u v huv
    (physicalCompleteOffers n) (fun _=>mem_physicalCompleteOffers) (fun e he=>hCan e he)
    hp hζ hS.2
  have hP : |signedSquare (prefixAdjacency G) u v-N*p^2|≤C*ζ*(N*p^2) := by
    rw [prefixAdjacency_square G huv]
    exact hPair
  have hRow (j : Fin n) : |(∑ x,prefixAdjacency G j x)-(N-1)*p|≤δ*N*p := by
    rw [prefixAdjacency_row G hDup hCan (fun e he=>(hGeo e he).2)]
    have hBase : |(degree G j.val:ℝ)-N*p|≤2*N^(-canonicalBFLError)*(N*p) := by
      apply le_of_not_gt
      intro h
      have hh : 2*N^(-canonicalBFLError)*(N*p)≤|(degree G j.val:ℝ)-N*p| := h.le
      exact hDegree ⟨j.val,mem_range.mpr j.isLt,le_rfl,hh⟩
    rw [show (degree G j.val:ℝ)-(N-1)*p=((degree G j.val:ℝ)-N*p)+p by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hp.le]
    have hSmall : N⁻¹*(N*p)=p := by field_simp [hn0.ne']
    change |(degree G j.val:ℝ)-N*p|+p≤(C*ζ+2*N^(-canonicalBFLError)+N⁻¹)*N*p
    rw [show (C*ζ+2*N^(-canonicalBFLError)+N⁻¹)*N*p =
      (C*ζ)*(N*p)+2*N^(-canonicalBFLError)*(N*p)+N⁻¹*(N*p) by ring,hSmall]
    linarith only [hBase,mul_nonneg (mul_nonneg hC hζ.le) (mul_nonneg hn0.le hp.le)]
  refine ⟨hP.trans ?_,hRow u,?_⟩
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hD (by positivity : 0≤N*p^2)
  · simpa only [prefixAdjacency_symm G] using hRow v

end
end JSP960.TrueFourCycle

module

public import TerminalEdgeMassNativePrefixHilbertIntegral
public import BookJointSurvivalCavityInterior
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset MeasureTheory intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_frobenius_duhamel {α τ : Type*} [Fintype α]
    (T : Finset τ) (A : EucOp α) (S B C : ℝ) (hS : 0≤S) (_hB : 0≤B)
    (J K F E : τ→ℝ→EuclideanSpace ℝ α)
    (hJ : ∀ τ∈T,ContinuousOn (J τ) (Set.Icc 0 S))
    (hK : ∀ τ∈T,ContinuousOn (K τ) (Set.Icc 0 S))
    (hE : ∀ τ∈T,Continuous (E τ))
    (hInit : ∀ τ∈T,J τ 0=K τ 0)
    (hsJ : ∀ τ∈T,∀ s∈Set.Ioo 0 S,HasDerivAt (J τ) (A (J τ s)+F τ s+E τ s) s)
    (hsK : ∀ τ∈T,∀ s∈Set.Ioo 0 S,HasDerivAt (K τ) (A (K τ s)+F τ s) s)
    (hOp : ∀ s∈Set.Icc 0 S,‖exp (s • A)‖≤B)
    (hBound : ∀ s∈Set.Icc 0 S,(∑ τ∈T,‖E τ s‖^2)≤C) :
    (∑ τ∈T,‖J τ S-K τ S‖^2)≤S^2*B^2*C := by
  let +nondep : NormedAlgebra ℚ (EucOp α) := NormedAlgebra.restrictScalars ℚ ℝ _
  let U (t : ℝ) := exp ((S-t) • A)
  let H (τ : τ) (t : ℝ) := U t (E τ t)
  have hCont0 : Continuous U := exp_continuous.comp
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hCont (τ : τ) (ht : τ∈T) : Continuous (H τ) := hCont0.clm_apply (hE τ ht)
  have hEq (τ : τ) (ht : τ∈T) : J τ S-K τ S=∫ t in (0:ℝ)..S,H τ t := by
    let z (t : ℝ) := J τ t-K τ t
    have hDiff (s : ℝ) (hs : s∈Set.Ioo 0 S) : HasDerivAt z (A (z s)+E τ s) s := by
      convert (hsJ τ ht s hs).sub (hsK τ ht s hs) using 1
      simp only [z,map_sub]
      abel
    have Hr := vector_duhamel_identity_interior A z (E τ) S hS
      ((hJ τ ht).sub (hK τ ht)) hDiff ((hCont τ ht).intervalIntegrable 0 S)
    change z S=(exp (S • A)) (z 0)+∫ t in (0:ℝ)..S,H τ t at Hr
    simpa only [z,hInit τ ht,sub_self,map_zero,zero_add] using Hr
  simp_rw [sum_congr rfl (fun τ ht=>congrArg (fun x=>‖x‖^2) (hEq τ ht))]
  have hF (t : ℝ) (ht : t∈Set.Icc 0 S) : (∑ τ∈T,‖H τ t‖^2)≤B^2*C := by
    have hU : ‖U t‖≤B := hOp (S-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine (sum_le_sum (g:=fun τ=>B^2*‖E τ t‖^2) (fun τ _=>?_)).trans ?_
    · have H₀ := ((U t).le_opNorm (E τ t)).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) H₀ 2).trans_eq (mul_pow B _ 2)
    · rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hBound t ht) (sq_nonneg _)
  exact (degree_gate_hilbert_integral_family T S (B^2*C) hS H hCont hF).trans_eq (by ring)

#print axioms degree_gate_frobenius_duhamel
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

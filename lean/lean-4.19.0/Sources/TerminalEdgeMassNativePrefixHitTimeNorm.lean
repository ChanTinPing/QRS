module

public import TerminalEdgeMassNativePrefixFrobeniusIntegral
public import TerminalEdgeMassNativePrefixHitResidualForceNorm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_hit_time_norm (T : Finset Offer) (s : ℝ) (hs : 0≤s)
    (F : Offer→Edge→Offer→ℝ→ℝ)
    (hF : ∀ q∈T,∀ e∈q.edges.toFinset,∀ τ∈T,Continuous (F q e τ))
    (B : ℝ)
    (hB : ∀ t∈Set.Icc 0 s,(∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(F q e τ t)^2)≤B) :
    (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(∫ t in (0:ℝ)..s,F q e τ t)^2)≤s^2*B := by
  let A := T.sigma (fun q=>q.edges.toFinset ×ˢ T)
  let G (a : Sigma (fun _ : Offer => Edge×Offer)) (t : ℝ) := F a.1 a.2.1 a.2.2 t
  have hG (a : Sigma (fun _ : Offer => Edge×Offer)) (ha : a∈A) : Continuous (G a) := by
    have H := mem_sigma.mp ha
    exact hF a.1 H.1 a.2.1 (mem_product.mp H.2).1 a.2.2 (mem_product.mp H.2).2
  have hI (t : ℝ) :
      (∑ a∈A,(G a t)^2)=(∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(F q e τ t)^2) := by
    dsimp only [A,G]
    rw [sum_sigma]
    exact sum_congr rfl (fun q _=>sum_product' _ _ (fun e τ=>(F q e τ t)^2))
  have hE :
      (∑ a∈A,(∫ t in (0:ℝ)..s,G a t)^2)=
      (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(∫ t in (0:ℝ)..s,F q e τ t)^2) := by
    dsimp only [A,G]
    rw [sum_sigma]
    exact sum_congr rfl (fun q _=>sum_product' _ _ (fun e τ=>(∫ t in (0:ℝ)..s,F q e τ t)^2))
  rw [←hE]
  refine (degree_gate_frobenius_integral A s hs G hG).trans ?_
  have hSum : Continuous (fun t=>∑ a∈A,(G a t)^2) :=
    continuous_finset_sum _ (fun a ha=>(hG a ha).pow 2)
  have hInt := integral_mono_on (μ:=volume) hs (hSum.intervalIntegrable 0 s) (show IntervalIntegrable (fun _ : ℝ=>B) volume 0 s from continuous_const.intervalIntegrable _ _)
    (fun t ht=>by rw [hI]; exact hB t ht)
  refine (mul_le_mul_of_nonneg_left hInt hs).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

#print axioms degree_gate_hit_time_norm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

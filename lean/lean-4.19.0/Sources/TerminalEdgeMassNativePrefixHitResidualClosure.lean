module

public import TerminalEdgeMassNativePrefixHitTimeNorm
public import TerminalEdgeMassNativePrefixHitAggregation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_hit_residual_closure (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (s h d B L P E₀ : ℝ)
    (hs : 0≤s) (hh : 0<h) (hd : 0≤d) (hB : 0≤B) (hL : 0≤L)
    (hRow : ∀ e∈G.toFinset,degreeGateIncDegree T e≤d)
    (W : Offer→ℝ) (b : Edge→ℝ)
    (hW : ∀ e∈G.toFinset,∀ q∈T,|b e*W q|≤B)
    (w : ℝ→Edge→Offer→ℝ) (J : ℝ→Edge→Offer→ℝ) (D : ℝ→Edge→Offer→Offer→ℝ)
    (Y : Edge→Offer→Offer→ℝ)
    (hw : ∀ t∈Set.Icc 0 s,∀ q∈T,∀ e∈q.edges.toFinset, |w t e q|≤B ∧ |1-w t e q|≤L)
    (hC : ∀ q∈T,∀ e∈q.edges.toFinset,∀ τ∈T,
      Continuous (fun t=>degreeGateHitResponseForcing h (w t) (J t) (D t) q e τ))
    (hJ : ∀ t∈Set.Icc 0 s,(∑ e∈G.toFinset,∑ τ∈T,(J t e τ)^2)≤P)
    (hD : ∀ t∈Set.Icc 0 s,(∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(D t e q τ)^2)≤E₀)
    (hY : ∀ q∈T,∀ e∈q.edges.toFinset,∀ τ∈T,
        Y e q τ+(s/h)*(if degreeGateAttenuated e q τ then 1 else 0)=
          ∫ t in (0:ℝ)..s,degreeGateHitResponseForcing h (w t) (J t) (D t) q e τ)
    (R₀ : ℝ)
    (hR₀ : (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(D s e q τ-Y e q τ)^2)≤R₀) :
    let V := (3/h^2)*(L^2*(6*d*(T.card:ℝ))+B^2*(9*d*P+9*E₀))
    let A (e : Edge) (q τ : Offer) := D s e q τ+(s/h)*(if degreeGateAttenuated e q τ then 1 else 0)
    (∑ e∈G.toFinset,∑ τ∈T,((b e/h)*
      (∑ q∈T.filter (fun q=>e∈q.edges),W q*(∑ f∈q.edges.toFinset,A f q τ)))^2)≤
      (9*d*B^2/h^2)*(2*R₀+2*s^2*V) := by
  intro V A
  let F (q : Offer) (e : Edge) (τ : Offer) (t : ℝ) :=
    degreeGateHitResponseForcing h (w t) (J t) (D t) q e τ
  have hF (t : ℝ) (ht : t∈Set.Icc 0 s) :
      (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(F q e τ t)^2)≤V := by
    refine (degree_gate_hit_response_force_norm G T hT h d B L hh hB hL hRow
        (w t) (J t) (D t) (hw t ht)).trans ?_
    dsimp only [V]
    gcongr
    · exact hJ t ht
    · exact hD t ht
  have hI := degree_gate_hit_time_norm T s hs F hC V hF
  have hA (q : Offer) (hq : q∈T) (e : Edge) (he : e∈q.edges.toFinset) (τ : Offer) (hτ : τ∈T) :
      (A e q τ)^2≤2*(D s e q τ-Y e q τ)^2+2*(∫ t in (0:ℝ)..s,F q e τ t)^2 := by
    have H : A e q τ=(D s e q τ-Y e q τ)+(∫ t in (0:ℝ)..s,F q e τ t) := by
      unfold A
      rw [←hY q hq e he τ hτ]
      ring
    rw [H]
    nlinarith only [sq_nonneg (D s e q τ-Y e q τ-(∫ t in (0:ℝ)..s,F q e τ t))]
  have hBound :
      (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(A e q τ)^2)≤2*R₀+2*s^2*V := by
    refine (sum_le_sum (fun q hq=>sum_le_sum (fun e he=>sum_le_sum (fun τ hτ=>hA q hq e he τ hτ)))).trans ?_
    simp only [sum_add_distrib,←mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hR₀ (by norm_num)) (mul_le_mul_of_nonneg_left hI (by norm_num))).trans_eq (by ring)
  exact (degree_gate_hit_aggregate_frob G T hT T b W A h d B hh hd hB hRow hW).trans
    (mul_le_mul_of_nonneg_left hBound (by positivity))

#print axioms degree_gate_hit_residual_closure
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

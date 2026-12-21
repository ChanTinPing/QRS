module

public import TerminalEdgeMassNativePrefixChildTransport
public import TerminalEdgeMassNativePrefixPaidHitNorm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_child_local_occurrence_frobenius {ι : Type*} (T : Finset Offer)
    (U : Finset ι) (F : Edge→Offer→ι→ℝ) :
    (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈U,(∑ f∈q.edges.toFinset.erase e,F f q τ)^2)≤
      9*(∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈U,(F e q τ)^2) := by
  classical
  have hOne (q : Offer) (e : Edge) (τ : ι) :
      (∑ f∈q.edges.toFinset.erase e,F f q τ)^2≤3*(∑ f∈q.edges.toFinset,(F f q τ)^2) := by
    have H := sum_mul_sq_le_sq_mul_sq (q.edges.toFinset.erase e) (fun _=>(1:ℝ)) (fun f=>F f q τ)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H
    refine H.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _=>sq_nonneg _) (by norm_num))
    · exact_mod_cast (show (q.edges.toFinset.erase e).card≤3 from
        (card_le_card (erase_subset _ _)).trans (by rw [degree_gate_offer_card]))
    · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>sq_nonneg _)
  calc
    _ ≤ ∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈U,3*(∑ f∈q.edges.toFinset,(F f q τ)^2) :=
      sum_le_sum (fun q _=>sum_le_sum (fun e _=>sum_le_sum (fun τ _=>hOne q e τ)))
    _ = _ := by
      simp only [←mul_sum,Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]
      have hX (q : Offer) : (∑ τ∈U,∑ f∈q.edges.toFinset,(F f q τ)^2)=
          ∑ f∈q.edges.toFinset,∑ τ∈U,(F f q τ)^2 := sum_comm
      simp only [hX,←mul_sum]
      push_cast
      ring

def degreeGateHitResponseForcing (h : ℝ) (w : Edge→Offer→ℝ)
    (J : Edge→Offer→ℝ) (D : Edge→Offer→Offer→ℝ) (q : Offer) (e : Edge) (τ : Offer) : ℝ :=
  ((1-w e q)*(if degreeGateAttenuated e q τ then 1 else 0)+
    w e q*(∑ f∈q.edges.toFinset.erase e,(J f τ+D f q τ)))/h

theorem degree_gate_hit_response_force_norm (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h d B L : ℝ) (hh : 0<h) (_hB : 0≤B) (_hL : 0≤L)
    (hRow : ∀ e∈G.toFinset,degreeGateIncDegree T e≤d)
    (w : Edge→Offer→ℝ) (J : Edge→Offer→ℝ) (D : Edge→Offer→Offer→ℝ)
    (hw : ∀ q∈T,∀ e∈q.edges.toFinset,|w e q|≤B ∧ |1-w e q|≤L) :
    (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(degreeGateHitResponseForcing h w J D q e τ)^2)≤
       (3/h^2)*(L^2*(6*d*(T.card:ℝ))+B^2*(9*d*(∑ e∈G.toFinset,∑ τ∈T,(J e τ)^2)+
          9*(∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈T,(D e q τ)^2))) := by
  classical
  let k (q : Offer) (e : Edge) (τ : Offer) := if degreeGateAttenuated e q τ then (1:ℝ) else 0
  let A (q : Offer) (e : Edge) (τ : Offer) := (∑ f∈q.edges.toFinset.erase e,J f τ)
  let C (q : Offer) (e : Edge) (τ : Offer) := (∑ f∈q.edges.toFinset.erase e,D f q τ)
  have hOne (q : Offer) (hq : q∈T) (e : Edge) (he : e∈q.edges.toFinset) (τ : Offer) :
      (degreeGateHitResponseForcing h w J D q e τ)^2≤
        (3/h^2)*(L^2*(k q e τ)^2+B^2*((A q e τ)^2+(C q e τ)^2)) := by
    have hSq (x B : ℝ) (H : |x|≤B) : x^2≤B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) H 2
    have h₁ := hSq (1-w e q) L (hw q hq e he).2
    have h₂ := hSq (w e q) B (hw q hq e he).1
    have hEq : degreeGateHitResponseForcing h w J D q e τ =
        ((1-w e q)*k q e τ+w e q*A q e τ+w e q*C q e τ)/h := by
      unfold degreeGateHitResponseForcing
      simp only [sum_add_distrib,k,A,C]
      ring
    rw [hEq,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    have hP (x y z : ℝ) : (x+y+z)^2≤3*(x^2+y^2+z^2) := by
      nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
    refine (hP _ _ _).trans ?_
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (k q e τ)))
      (add_le_add (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (A q e τ)))
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (C q e τ))))
    rw [mul_pow,mul_pow,mul_pow]
    field_simp
    nlinarith only [hsum]
  refine (sum_le_sum (fun q hq=>sum_le_sum (fun e he=>sum_le_sum (fun τ _=>hOne q hq e he τ)))).trans ?_
  simp only [mul_add,sum_add_distrib,←mul_sum]
  have hK := degree_gate_paid_hit_atom_norm G T hT d hRow
  have hA := degree_gate_child_occurrence_frobenius G T hT T J d hRow
  have hC := degree_gate_child_local_occurrence_frobenius T T D
  have H := add_le_add
    (mul_le_mul_of_nonneg_left hK (show 0≤(3/h^2)*L^2 by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left hA (show 0≤(3/h^2)*B^2 by positivity))
      (mul_le_mul_of_nonneg_left hC (show 0≤(3/h^2)*B^2 by positivity)))
  dsimp [k,A,C]
  convert H using 1 <;> ring

#print axioms degree_gate_hit_response_force_norm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

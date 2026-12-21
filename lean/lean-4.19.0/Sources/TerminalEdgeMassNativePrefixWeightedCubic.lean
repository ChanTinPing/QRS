module

public import TerminalEdgeMassNativePrefixTraceThreeNormalized
public import TerminalEdgeMassNativePrefixWeightedLinearize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_weighted_cubic_cross_bound {α : Type*} (R : Finset α)
    (A E : α→α→ℝ) {δ : ℝ} (_hδ : 0≤δ)
    (hA : ∀ x∈R,∀ y∈R,0≤A x y)
    (hD : ∀ x∈R,∀ y∈R,|E x y|≤δ*A x y) :
    |∑ x∈R,∑ y∈R,∑ z∈R,(E x y*A y z*A z x)| ≤
      δ*(∑ x∈R,∑ y∈R,∑ z∈R,(A x y*A y z*A z x)) := by
  simp_rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx=>?_ )
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy=>?_ )
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz=>?_ )
  rw [abs_mul,abs_mul,abs_of_nonneg (hA y hy z hz),abs_of_nonneg (hA z hz x hx)]
  calc
    _ ≤ (δ*A x y)*A y z*A z x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD x hx y hy) (hA y hy z hz))
        (hA z hz x hx)
    _ = _ := by ring

theorem degree_gate_physical_weighted_cubic_cross (N r : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N) (hr : ¬degreeGateTripleLarge N r G)
    (h : ℝ) (hh : 0<h) (E : Edge→Edge→ℝ) {δ : ℝ} (hδ : 0≤δ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let R := G.toFinset
    let A := degreeGateNormalizedAdj T h
    (∀ x∈R,∀ y∈R,|E x y|≤δ*A x y) →
    |∑ x∈R,∑ y∈R,∑ z∈R,(E x y*A y z*A z x)|≤
      δ*((27+27*(r:ℝ))*(T.card:ℝ)/h^3) := by
  intro T R A hD
  have hn (x : Edge) (_ : x∈R) (y : Edge) (_ : y∈R) : 0≤A x y := by
    dsimp [A,degreeGateNormalizedAdj]
    rw [degree_gate_adj_is_indicator]
    split_ifs <;> positivity
  exact (degree_gate_weighted_cubic_cross_bound R A E hδ hn hD).trans <|
    mul_le_mul_of_nonneg_left (degree_gate_actual_trace_cube N r G hG hr h hh) hδ

#print axioms degree_gate_physical_weighted_cubic_cross
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

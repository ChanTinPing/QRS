module

public import TerminalEdgeMassNativePrefixTraceThreeCap
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNormalizedColumn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_actual_trace_cube (N r : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N) (hr : ¬degreeGateTripleLarge N r G)
    (h : ℝ) (hh : 0<h) :
    let T := liveProposals (physicalCompleteOffers N) G
    let R := G.toFinset
    let A := degreeGateNormalizedAdj T h
    (∑ e∈R,∑ f∈R,∑ j∈R,A e f*A f j*A j e) ≤
      (27+27*(r:ℝ))*(T.card:ℝ)/h^3 := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  let R := G.toFinset
  let A := degreeGateNormalizedAdj T h
  change (∑ e∈R,∑ f∈R,∑ j∈R,A e f*A f j*A j e) ≤ _
  have hT : ∀ q∈T,Eligible G q := fun q hq=>(mem_filter.mp hq).2
  have hc := degree_gate_trace_three_card G T (range N) hT
    (fun e he=>⟨mem_range.mpr ((hG e he).1.trans (hG e he).2),mem_range.mpr (hG e he).2⟩)
  have hk := degree_gate_k4_of_no_large_upper N r G (fun e he=>(hG e he).1) hr
  have hcard₀ := hc.trans (Nat.add_le_add_left hk _)
  have hcard : ((degreeGateTraceThreeRoster G T).card:ℝ) ≤
      (27+27*(r:ℝ))*(T.card:ℝ) := by
    push_cast at *
    have H : ((degreeGateTraceThreeRoster G T).card:ℝ) ≤
        27*(T.card:ℝ)+(T.card:ℝ)*(27*(r:ℝ)) := by exact_mod_cast hcard₀
    nlinarith only [H]
  have hx : ∀ e f j, A e f*A f j*A j e =
      if degreeGateAdjWitness T e f ∧ degreeGateAdjWitness T f j ∧
        degreeGateAdjWitness T j e then 1/h^3 else 0 := by
    intro e f j
    simp only [A,degreeGateNormalizedAdj,degree_gate_adj_is_indicator]
    by_cases h1 : degreeGateAdjWitness T e f <;> by_cases h2 : degreeGateAdjWitness T f j <;>
      by_cases h3 : degreeGateAdjWitness T j e <;> simp [h1,h2,h3]
    all_goals ring
  have hS : (∑ e∈R,∑ f∈R,∑ j∈R,A e f*A f j*A j e) =
      ((degreeGateTraceThreeRoster G T).card:ℝ)/h^3 := by
    have hP : (∑ e∈R,∑ f∈R,∑ j∈R,A e f*A f j*A j e) =
        ∑ e∈R,∑ z∈R ×ˢ R,A e z.1*A z.1 z.2*A z.2 e := by
      apply sum_congr rfl
      intro e _
      exact (sum_product' R R (fun f j => A e f*A f j*A j e)).symm
    rw [hP,←sum_product']
    simp_rw [hx]
    rw [←sum_filter]
    simp [degreeGateTraceThreeRoster,R,div_eq_mul_inv]
  rw [hS]
  exact div_le_div_of_nonneg_right hcard (by positivity)

#print axioms degree_gate_actual_trace_cube
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

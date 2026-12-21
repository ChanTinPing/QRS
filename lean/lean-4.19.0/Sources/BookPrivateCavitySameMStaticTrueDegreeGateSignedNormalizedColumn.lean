module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedColumnActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeGateNormalizedAdj (A : Finset Offer) (h : ℝ) (e f : Edge) : ℝ :=
  degreeGateTriangleAdj A e f / h

def degreeGateNormalizedAdjSq (R : Finset Edge) (A : Finset Offer) (h : ℝ) (e f : Edge) : ℝ :=
  ∑ g∈R,degreeGateNormalizedAdj A h e g*degreeGateNormalizedAdj A h g f

theorem degree_gate_normalized_adj_sq_eq (R : Finset Edge) (A : Finset Offer) (h : ℝ) (e f : Edge) :
    degreeGateNormalizedAdjSq R A h e f = degreeGateWalk2 R A e f / h^2 := by
  unfold degreeGateNormalizedAdjSq degreeGateWalk2 degreeGateNormalizedAdj
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro g _
  rw [div_mul_div_comm,pow_two]

theorem degree_gate_normalized_walk_columns (N r : ℕ) (G : Graph) (A : Finset Offer)
    (hA : ∀ t∈A,Eligible G t) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N)
    (hT : ¬degreeGateTripleLarge N r G) (h : ℝ) (hh : 0<h)
    (hRow : ∀ e∈G,degreeGateIncDegree A e≤2*h)
    (e : Edge) (he : e∈G) :
    (∑ f∈G.toFinset,(degreeGateNormalizedAdj A h e f)^2) ≤ 4/h ∧
    (∑ f∈G.toFinset,(degreeGateNormalizedAdjSq G.toFinset A h e f)^2) ≤
      16*(1+(r+4:ℕ))/h^2 := by
  classical
  constructor
  · have H : (∑ f∈G.toFinset,(degreeGateNormalizedAdj A h e f)^2) =
        (2*degreeGateIncDegree A e)/h^2 := by
      unfold degreeGateNormalizedAdj
      simp_rw [div_pow,←Finset.sum_div]
      rw [←degree_gate_adj_row_sum G A hA]
      congr 1
      apply sum_congr rfl
      intro f _
      rw [degree_gate_adj_is_indicator]
      split_ifs <;> norm_num
    rw [H]
    apply (div_le_iff₀ (by positivity : 0<h^2)).mpr
    have hb := hRow e he
    rw [show 4/h*h^2=4*h by field_simp [hh.ne']; ring]
    linarith only [hb]
  · have H := degree_gate_walk2_l2_actual_no_large N r G A hA hG hT (2*h)
      (by positivity) hRow e he
    simp_rw [degree_gate_normalized_adj_sq_eq,div_pow,←Finset.sum_div]
    apply (div_le_iff₀ (by positivity : 0<(h^2)^2)).mpr
    refine H.trans_eq ?_
    field_simp [hh.ne']
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

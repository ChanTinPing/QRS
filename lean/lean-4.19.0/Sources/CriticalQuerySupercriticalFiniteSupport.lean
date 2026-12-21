module

public import CriticalQuerySupercriticalSupportCardinality
public import CriticalQuerySupercriticalReferenceCountTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section

theorem native_finite_queried_supercritical_support_separation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hh : q≤1/2) (L : ℕ) (t : ℝ) (ht : 0≤t) :
    1-Real.exp ((k.choose 2:ℝ)*q*(Real.exp (-t)-1)+t*L+2*((k:ℝ)*q)^3)-
      (U.card:ℝ)^k*q^L/Real.exp (-2*((k:ℝ)*q)^3) ≤
      halfMassL1 (nativeHostHoleLabelledLaw G U k hk d) (nativeERResidualLabelledLaw k q hq h1) := by
  let Q := nativeERResidualOrdinalLaw k q hq h1
  let bad := fun F : Finset (Fin k×Fin k)=>(nativeCanvasPositivePairs k F).card<L
  let ζ := Real.exp (-2*((k:ℝ)*q)^3)
  have hζ : 0<ζ := Real.exp_pos _
  have hA (F : Finset (Fin k×Fin k)) (hF : ¬bad F) : Q.mass F≤q^L/ζ :=
    native_reference_many_edge_atom k L q hq h1 ζ hζ
      (native_reference_triangle_veto_positive_bound k q hq.le h1 hh) F (Nat.le_of_not_gt hF)
  have hD := native_quenched_support_tv_lower G U k hk d Q bad (q^L/ζ) (by positivity) hA
  have hQ := native_tf_ER_lower_count_tail k L q hq h1 hh t ht
  rw [native_er_uniform_relabel_is_same_TF_law]
  refine le_trans ?_ hD
  change eventProb Q bad≤_ at hQ
  rw [mul_div_assoc]
  exact sub_le_sub_right (sub_le_sub_left hQ _) _

#print axioms native_finite_queried_supercritical_support_separation
end
end JSP960.CriticalQuery.FixedSample


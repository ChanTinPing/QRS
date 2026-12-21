module

public import Response.Zigzag.Family
@[expose] public section

/-! The edge-field normalization for the sparse second moment factors
exactly, including for two different residual vertex sets. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n : ℕ}

def fieldTerm (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (G : Graph n) : ℝ :=
  Zigzag.miss R G * exp (∑ e ∈ G.val, θ e)

def fieldNormaliser (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) : ℝ :=
  ∏ e ∈ ER.pairs n \ R, (1+exp (θ e))

theorem fieldTerm_sum (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) :
    (∑ G, fieldTerm R θ G) = fieldNormaliser R θ := by
  have sets : ((ER.pairs n).powerset.filter fun S => Disjoint S R) =
      (ER.pairs n \ R).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_sdiff]
  unfold fieldTerm Zigzag.miss
  simp only [ite_mul, one_mul, zero_mul, Real.exp_sum]
  rw [graph_sum (fun S : ER.Edges n => if Disjoint S R then ∏ e ∈ S, exp (θ e) else 0),
    ← sum_filter, sets]
  simpa only [fieldNormaliser, prod_const_one, mul_one, add_comm _ (1:ℝ)] using
    (Finset.prod_add (fun e => exp (θ e)) (fun _ => (1:ℝ)) (ER.pairs n \ R)).symm

theorem fieldTerm_mul (R S : ER.Edges n) (θ ξ : Fin n × Fin n → ℝ) (G : Graph n) :
    fieldTerm R θ G * fieldTerm S ξ G = fieldTerm (R ∪ S) (fun e => θ e + ξ e) G := by
  unfold fieldTerm
  rw [sum_add_distrib, exp_add, mul_mul_mul_comm, miss_union]

theorem field_pair_ratio (R S : ER.Edges n) (θ ξ : Fin n × Fin n → ℝ) :
    ((Fintype.card (Graph n):ℝ) * (∑ G, fieldTerm R θ G * fieldTerm S ξ G)) /
      ((∑ G, fieldTerm R θ G) * (∑ G, fieldTerm S ξ G)) =
    (Fintype.card (Graph n):ℝ) * fieldNormaliser (R ∪ S) (fun e => θ e + ξ e) /
      (fieldNormaliser R θ * fieldNormaliser S ξ) := by
  simp only [fieldTerm_mul, fieldTerm_sum]

end Response.Zigzag.Replica.FibreRepair

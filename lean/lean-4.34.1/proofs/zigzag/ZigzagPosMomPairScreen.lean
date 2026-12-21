module

public import ZigzagPosMomScreen
@[expose] public section

/-! Two bounds for the screened product. A nonzero product
certifies separation. Sparse pairs pay only the single common
count gate, while other pairs pay the truncation cap. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f g m : ℕ} {P Q : Finset (Block x)} {D r z κ ε : ℝ}

def innerCost (b k f g m : ℕ) (D z κ r : ℝ) (P Q : Finset (Block x)) :=
  finiteMean (fun G => screened b k f g m D z κ r P G*screened b k f g m D z κ r Q G)

theorem incompatible (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    (p : Witness.Shape P b g) (q : Witness.Shape Q b g) (hm : 2 ≤ m)
    (sep : ¬Witness.Separated P Q m D) (z κ r : ℝ) :
    innerCost b k f g m D z κ r P Q = 0 := by
  unfold innerCost finiteMean
  rw [sum_eq_zero,zero_div]
  intro G _
  by_cases a : screened b k f g m D z κ r P G = 0
  · rw [a,zero_mul]
  have d : screened b k f g m D z κ r Q G = 0 := by
    by_contra u
    exact sep (compatible hb bp p q hm a u)
  rw [d,mul_zero]

theorem sparse_bound (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    (g m : ℕ) (D z κ r : ℝ) (P Q : Finset (Block x)) :
    innerCost b k f g m D z κ r P Q ≤ cutPair b k P Q (rawTilt x f) r/
      (highGraphSingleBenchmark x k b f)^2 := by
  unfold innerCost cutPair finiteMean
  conv_rhs => rw [div_right_comm,Finset.sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro G _
  have a := screened_bounds hb bp g m D z κ r P G
  have d := screened_bounds hb bp g m D z κ r Q G
  refine (mul_le_mul a.2.2.1 d.2.2.1 d.1 (a.1.trans a.2.2.1)).trans_eq ?_
  rw [sq,div_mul_div_comm]
  simp only [gated,step]
  split <;> ring

def excess (x b k f : ℕ) (z κ ε : ℝ) :=
  cutoff x b k z κ/highGraphSingleBenchmark x k b f *
    (exp (ηBound x b k*f+ε)/(2:ℝ)^f)

theorem long_bound {n : ℕ} {V : Block n} {h : V.card = x}
    (a : Absent h b k f P ε) (hb : 0 < b) (qf : (internal Q).card = f)
    (g m : ℕ) (D z κ r : ℝ) :
    innerCost b k f g m D z κ r P Q ≤
      excess x b k f z κ ε * (2:ℝ)^(internal P ∩ internal Q).card := by
  let C := cutoff x b k z κ/highGraphSingleBenchmark x k b f
  have cn : 0 ≤ C := div_nonneg (exp_pos _).le a.positive.le
  have u := mul_le_mul_of_nonneg_left (a.test (internal Q) (internal_legal Q)) cn
  have w : innerCost b k f g m D z κ r P Q ≤ C*finiteMean
      (fun G => uncut b k f P G*Zigzag.miss (internal Q) G) := by
    unfold innerCost finiteMean
    rw [← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro G _
    have d := screened_bounds hb a.positive g m D z κ r P G
    have v := screened_bounds hb a.positive g m D z κ r Q G
    by_cases e : screened b k f g m D z κ r Q G = 0
    · rw [e,mul_zero]
      exact mul_nonneg cn (mul_nonneg (d.1.trans d.2.1) (by unfold Zigzag.miss;positivity))
    have s := (screened_support hb a.positive e).2.1
    rw [Zigzag.miss,ite_eq_left s,mul_one,mul_comm C]
    exact mul_le_mul d.2.1 v.2.2.2 v.1 (d.1.trans d.2.1)
  refine (w.trans u).trans_eq ?_
  have e : (internal Q \ internal P).card+(internal P ∩ internal Q).card = f := by
    rw [inter_comm,card_sdiff_add_card_inter,qf]
  unfold excess
  rw [qf,show (2:ℝ)^f = 2^(internal Q \ internal P).card*2^(internal P ∩ internal Q).card by
    rw [← pow_add,e]]
  change C*_ = C*_*_
  field_simp

#print axioms long_bound
end CountGate

end Response.Zigzag.Replica.FibreRepair

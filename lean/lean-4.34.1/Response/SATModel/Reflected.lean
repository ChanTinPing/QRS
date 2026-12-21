module

public import Response.SATModel.UnitLog
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/-- Mirror a triangular table without duplicating the diagonal. -/
def reflected (K : ℕ → ℕ → ℝ) (i j : ℕ) := K (min i j) (max i j)
def bill (w : ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n,∑ j ∈ range n,w i*w j*reflected K i j
def meter (w : ℕ → ℝ) (k n : ℕ) := ∑ i ∈ range n,w i*block k i n

theorem reflected_eq {i j : ℕ} (hij : i ≤ j) (K : ℕ → ℕ → ℝ) :
    reflected K i j = K i j := by rw [reflected,min_eq_left hij,max_eq_right hij]

theorem crossed_eq {i j : ℕ} (hij : i ≤ j) (K : ℕ → ℕ → ℝ) :
    reflected K j i = K i j := by rw [reflected,min_eq_right hij,max_eq_left hij]

theorem step_block {i n : ℕ} (h : i ≤ n) (k : ℕ) :
    block k i (n+1) = block k i n * (position k).val := by
  unfold block
  by_cases he : k = 0
  · simp [he,position]
  rw [ite_eq_right he,ite_eq_right he]
  have hp : (position (n+1-i)).val = (position (n-i)).val * (31/32) := by
    rw [show n+1-i=n-i+1 by omega]
    exact pow_succ _ _
  rw [hp,←mul_assoc,mul_pow]
  rfl

theorem meter_step (w : ℕ → ℝ) (k n : ℕ) :
    meter w k (n+1) = (meter w k n + w n*block k n n)*(position k).val := by
  rw [meter,meter,sum_range_succ,add_mul,sum_mul,step_block le_rfl,←mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [step_block (mem_range.mp hi).le,mul_assoc]

theorem bill_step (w : ℕ → ℝ) (k n : ℕ) :
    bill w (n+1) (block k) = bill w n (block k) +
      w n*(2*meter w k n + w n*block k n n) := by
  rw [bill,bill,sum_range_succ]
  simp only [sum_range_succ,sum_add_distrib]
  have h₁ : ∑ i ∈ range n,w i*w n*reflected (block k) i n = w n * meter w k n := by
    rw [meter,mul_sum]
    apply sum_congr rfl;intro i hi
    rw [reflected_eq (mem_range.mp hi).le];ring
  have h₂ : ∑ i ∈ range n,w n*w i*reflected (block k) n i = w n * meter w k n := by
    rw [meter,mul_sum]
    apply sum_congr rfl;intro i hi
    rw [crossed_eq (mem_range.mp hi).le];ring
  rw [h₁,h₂,reflected_eq le_rfl]
  ring

theorem true_bill (w : ℕ → ℝ) (n : ℕ) :
    let v := ∑ i ∈ range n,w i • letter (position i)
    bill w n sitePair = ⟪v,v⟫ := by
  simp only [bill,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases le_total i j with h|h
  · rw [reflected_eq h,sitePair,real_inner_comm,mul_assoc]
  · rw [crossed_eq h,sitePair,mul_assoc]

theorem trunc_bill (w : ℕ → ℝ) (ht : ∑ i ∈ range 861, |w i| ≤ 2) :
    |bill w 861 approxCharge - bill w 861 sitePair| ≤ 4/10^31 := by
  unfold bill
  simp only [←sum_sub_distrib,←mul_sub]
  have hr (i j : ℕ) (hi : i ∈ range 861) (hj : j ∈ range 861) :
      |reflected approxCharge i j-reflected sitePair i j| ≤ 1/10^31 := by
    exact (quoted_fee (min_le_max) (max_le (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (by norm_num)
  calc
    _ ≤ ∑ i ∈ range 861,∑ j ∈ range 861,|w i| * |w j| * (1/10^31) := by
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum;intro i hi
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum;intro j hj
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i j hi hj) (by positivity)
    _ ≤ _ := by
      simp only [←sum_mul,←mul_sum]
      have h := mul_le_mul ht ht (sum_nonneg (fun i _ => abs_nonneg _)) (by norm_num)
      exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤1/10^31)).trans_eq (by norm_num)

#print axioms bill_step
#print axioms true_bill
#print axioms trunc_bill
end Response.SATModel.Field.Mesh

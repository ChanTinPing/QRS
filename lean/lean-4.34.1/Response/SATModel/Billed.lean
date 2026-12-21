module

public import Response.SATModel.FeeCode
public import Response.SATModel.Reflected
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/-- The constant column multiplies min(i,j). The other columns use the
same repeated standing kernel at exponents 1 through 72. -/
def tariff (k : ℕ) : ℝ := (integerCoeff k:ℝ)/tariffUnit

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) :
    sumZ f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,sum_range_succ]

theorem basis_pos : 0 < basis72 := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
theorem tariff_pos : 0 < tariffUnit := Nat.mul_pos basis_pos (by positivity)

theorem tariff_size :
    ∑ k ∈ range 73,|tariff k| ≤ 20 := by
  have hu : (0:ℝ) < tariffUnit := by exact_mod_cast tariff_pos
  simp only [tariff,abs_div,abs_of_nonneg hu.le,←Int.cast_abs,←Nat.cast_natAbs,←sum_div]
  apply (div_le_iff₀ hu).mpr
  rw [←Nat.cast_sum,←running_eq]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le.mpr tariff_abs : _ ≤ (_:ℝ))

theorem tariff_zero : tariff 0 = poly (1/31) := by
  rw [tariff,integerCoeff,sumZ_eq,Int.cast_sum,sum_div,poly]
  apply sum_congr rfl
  intro k hk
  unfold pcoef tariffUnit
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ht : (31:ℝ)^(72-(k+1))*31^(k+1) = 31^72 := by
    rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hk)]
  rw [←ht,div_pow,one_pow,mul_comm ((31:ℝ)^(72-(k+1))),← mul_assoc (basis72:ℝ),
    mul_div_mul_right _ _ (by positivity)]
  ring

theorem tariff_succ (k : ℕ) : tariff (k+1) = -pcoef k := by
  have h (b : ℤ) (c : ℕ) : ((-b*31^72:ℤ):ℝ) / ((c*31^72:ℕ):ℝ) = -((b:ℝ)/c) := by
    rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,mul_div_mul_right _ _ (by norm_num : (31:ℝ)^72 ≠ 0),neg_div]
  exact h (weight72 k) basis72

theorem charge_split (i j : ℕ) :
    approxCharge i j = ∑ k ∈ range 73, tariff k * block k i j := by
  rw [sum_range_succ' _ 72,tariff_zero,approxCharge]
  conv_lhs => rhs; unfold poly
  simp only [tariff_succ,block,ite_eq_right (Nat.succ_ne_zero _),ite_true,
    neg_mul,sum_neg_distrib]
  ring

theorem bill_split (w : ℕ → ℝ) (n : ℕ) :
    bill w n approxCharge = ∑ k ∈ range 73,tariff k * bill w n (block k) := by
  simp only [bill,reflected,charge_split,mul_sum]
  rw [sum_comm (s:=range 73)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=range 73)]
  apply sum_congr rfl; intro j _
  exact sum_congr rfl (fun k _ => by ring)

#print axioms bill_split
#print axioms tariff_size
end Response.SATModel.Field.Mesh

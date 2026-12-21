module

public import Response.SAT.GRows
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ : Law} {a b t : ℝ} {i n : ℕ}

def atom (n i : ℕ) (a : ℝ) :=
  a * ((n.choose i : ℝ)*a^i*(1-a)^(n-i))

def trial (n : ℕ) (t b : ℝ) := b*(1-t*b)^n

def L (ρ : Law) (n i : ℕ) := ∫ a, atom n i a.val ∂ρ.toMeasure
def U (ρ : Law) (n : ℕ) (t : ℝ) := ∫ a, trial n t a.val ∂ρ.toMeasure

theorem atom_zero (h : n < i) (a : ℝ) : atom n i a = 0 := by
  simp [atom,Nat.choose_eq_zero_of_lt h]

theorem atom_nn (ha : a ∈ Set.Icc (0:ℝ) 1) (n i : ℕ) : 0 ≤ atom n i a := by
  have := ha.1
  have := sub_nonneg.mpr ha.2
  unfold atom
  positivity

theorem trial_nn (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ trial n t b :=
  mul_nonneg hb.1 (pow_nonneg
    (sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 ht.2).trans hb.2)) _)

theorem column (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    HasSum (fun n => atom n i a * trial n t b) (row i t a b) := by
  have hx := sub_nonneg.mpr ha.2
  have hy := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1.le ht.2).trans hb.2)
  have he : ‖(1-a)*(1-t*b)‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hx hy)]
    exact (mul_le_of_le_one_right hx (sub_le_self _ (mul_nonneg ht.1 hb.1.le))).trans_lt
      (sub_lt_self _ ha.1)
  apply (hasSum_nat_add_iff' i).mp
  rw [sum_eq_zero (fun k hk => by rw [atom_zero (mem_range.mp hk),zero_mul]),sub_zero]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one i he).mul_left
    (a*b*(a*(1-t*b))^i) using 1
  · funext n
    unfold atom trial
    rw [Nat.add_sub_cancel,pow_add,mul_pow,mul_pow]
    ring
  unfold row
  rw [show (1-(1-a)*(1-t*b))=a+(1-a)*t*b by ring,pow_succ,div_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem bin (n : ℕ) (a t : ℝ) :
    ∑ i ∈ range (n+1), atom n i a * (1-t)^i = trial n t a := by
  unfold trial
  rw [show 1-t*a = a*(1-t)+(1-a) by ring,add_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold atom
  rw [mul_pow]
  ring

theorem L_zero (ρ : Law) (h : n < i) : L ρ n i = 0 := by
  simp [L,atom_zero h]

theorem L_nn (ρ : Law) (n i : ℕ) : 0 ≤ L ρ n i :=
  integral_nonneg fun x => atom_nn x.property _ _

theorem L_bin (ρ : Law) (n : ℕ) (t : ℝ) :
    ∑ i ∈ range (n+1), L ρ n i * (1-t)^i = U ρ n t := by
  simp only [L,U,← integral_mul_const]
  rw [← integral_finsetSum]
  · simp only [bin]
  intro i _
  apply compact_int
  unfold atom
  fun_prop
end Response.SAT.Disk.Geo

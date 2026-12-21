module

public import Response.SATModel.CashBridge
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/- One real polynomial is used for every pair (and again to evaluate
the common logarithmic lattice step).  Its monomial coefficients are
kept as integers over a common denominator. -/
def pick (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem pick_eq (n k : ℕ) : pick n k = n.choose k := by
  rw [pick]
  split
  next h => rw [Nat.choose_eq_factorial_div_factorial h]
  next h => rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

def cent (k j : ℕ) : ℕ :=
  ((72:ℕ).factorial / (j+1)) * 3^(72-(j+1)) * 2^(k+1) * pick (j+1) (k+1)

def weight72 (k : ℕ) : ℤ := (-1:ℤ)^k * running (cent k) 72
def basis72 : ℕ := (72:ℕ).factorial * 3^72

def pcoef (k : ℕ) : ℝ := (weight72 k : ℝ) / basis72
def poly (v : ℝ) := ∑ k ∈ range 72, pcoef k * v^(k+1)

theorem cent_eq {j : ℕ} (hj : j < 72) (k : ℕ) :
    (cent k j:ℝ)/basis72 = 2^(k+1)*((j+1).choose (k+1):ℝ)/((j+1)*3^(j+1)) := by
  have h : (j+1) ∣ (72:ℕ).factorial := Nat.dvd_factorial (by omega) hj
  have hp : (0:ℝ)<(72:ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold cent basis72
  rw [pick_eq, Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_div h (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have he : (3:ℝ)^(72-(j+1))*3^(j+1) = 3^72 := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [←he]
  field_simp

theorem pcoef_eq (k : ℕ) :
    pcoef k = ∑ j ∈ range 72, -(-2:ℝ)^(k+1) * ((j+1).choose (k+1):ℝ) /
      ((j+1)*3^(j+1)) := by
  rw [pcoef,weight72,Int.cast_mul,Int.cast_natCast,running_eq,Nat.cast_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [mul_div_assoc,cent_eq (mem_range.mp hj),Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [show (-2:ℝ)= -1*2 by norm_num,mul_pow,pow_succ (-1:ℝ)]
  ring

theorem pad_binomial {j : ℕ} (hj : j < 72) (v : ℝ) :
    (∑ k ∈ range 72, (-2*v)^(k+1)*((j+1).choose (k+1):ℝ)) =
      (1-2*v)^(j+1)-1 := by
  rw [show (1-2*v)= -2*v+1 by ring,add_pow, sum_range_succ' _ (j+1)]
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one]
  rw [add_sub_cancel_right]
  symm
  apply sum_subset (range_mono hj)
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (show j+1<k+1 by simp only [mem_range] at hk;omega)]
  simp

theorem poly_eq (v : ℝ) :
    poly v = (∑ j ∈ range 72,(1/3:ℝ)^(j+1)/((j:ℝ)+1)) -
      ∑ j ∈ range 72, ((1-2*v)/3)^(j+1)/((j:ℝ)+1) := by
  simp only [poly,pcoef_eq,sum_mul]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  calc
    _ = (∑ k ∈ range 72,(-2*v)^(k+1)*((j+1).choose (k+1):ℝ)) *
        (-1/((j+1)*3^(j+1))) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_pow]
      ring
    _ = _ := by
      rw [pad_binomial (mem_range.mp hj),div_pow,div_pow,one_pow]
      field_simp
      ring

#print axioms poly_eq
end Response.SATModel.Field.Mesh

module

public import Response.SATModel.Envelope
@[expose] public section

/-!
# Integer Cauchy coefficients of both poles

Change variables to z=y/2. Then 2a has all coefficients +1, and
2b has constant coefficient +1 and every other coefficient -1.
All convolutions are consequently integral, even before rounding.
-/
noncomputable section
namespace Response.SATModel.Field.Poles
open Real Finset

abbrev Counts := ℕ → ℤ

def conv (u v : Counts) (n : ℕ) := ∑ k ∈ range (n+1), u k * v (n-k)
def needle (m n : ℕ) : ℤ := if n=m then 1 else 0
def iter (u : Counts) : ℕ → Counts
  | 0 => needle 0
  | n+1 => conv (iter u n) u

def plus : Counts := fun _ => 1
def minus : Counts := fun n => if n=0 then 1 else -1

def Expand (u : Counts) (y a : ℝ) : Prop :=
  HasSum (fun i : ℕ => (u i:ℝ)*(y/2)^i) a

variable {u v : Counts} {y a b : ℝ}

theorem Expand.times (hu : Expand u y a) (hv : Expand v y b) :
    Expand (conv u v) y (a*b) := by
  unfold Expand at *
  have hs := hasSum_sum_range_mul_of_summable_norm'
    hu.summable.norm hu.summable hv.summable.norm hv.summable
  rw [hu.tsum_eq,hv.tsum_eq] at hs
  apply hs.congr_fun
  intro n
  rw [conv,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Int.cast_mul]
  have he : (y/2)^i * (y/2)^(n-i) = (y/2)^n := by
    rw [←pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [←he]
  ring

theorem expand_needle (m : ℕ) (y : ℝ) : Expand (needle m) y ((y/2)^m) := by
  simpa [Expand,needle] using
    (hasSum_single m (f := fun n => (needle m n:ℝ)*(y/2)^n)
      (fun b hb => by simp [needle,hb]) (SummationFilter.unconditional ℕ))

theorem Expand.power (hu : Expand u y a) (m : ℕ) : Expand (iter u m) y (a^m) := by
  induction m with
  | zero => simpa [iter] using (expand_needle 0 y)
  | succ m ih => rw [iter,pow_succ]; exact ih.times hu

theorem expand_plus (hy : y ∈ Set.Ico (0:ℝ) 1) : Expand plus y (2*hot y) := by
  have ht : 0 < 2-y := by linarith [hy.2]
  have h₁ : 0 ≤ y/2 := by linarith [hy.1]
  have h₂ : y/2 < 1 := by linarith [hy.2]
  have he : 2*hot y = (1-y/2)⁻¹ := by rw [hot]; field_simp
  rw [he]
  simpa [plus,Expand] using (hasSum_geometric_of_lt_one h₁ h₂)

theorem expand_minus (hy : y ∈ Set.Ico (0:ℝ) 1) : Expand minus y (2*cold y) := by
  have h := expand_needle 0 y
  have h' := expand_plus hy
  unfold Expand at *
  have hs := (h.mul_left (2:ℝ)).sub h'
  rw [show 2*cold y = 2*(y/2)^0-2*hot y by rw [cold]; ring]
  apply hs.congr_fun
  intro n
  by_cases hn : n=0 <;> simp [plus,minus,needle,hn]
  ring

theorem head_iter (hu : u 0 = 1) (m : ℕ) : iter u m 0 = 1 := by
  induction m with
  | zero => simp [iter,needle]
  | succ m ih => simp [iter,conv,ih,hu]

theorem Expand.positive (hu : Expand u y a) (h₀ : u 0 = 1) (m : ℕ) :
    HasSum (fun n => ((u (n+1) : ℝ) / (2^m*2^(n+1))) * y^(n+1)) ((a - 1) / 2^m) := by
  have h := (hasSum_nat_add_iff' 1).mpr hu
  rw [Finset.sum_range_one,h₀,Int.cast_one,pow_zero,one_mul] at h
  apply (h.div_const ((2:ℝ)^m)).congr_fun
  intro n
  rw [div_pow]
  ring

#print axioms Expand.positive
end Response.SATModel.Field.Poles

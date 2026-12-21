module

public import Response.Regular.FromCycles
@[expose] public section

/-! The two short lengths are forbidden regardless of whether a cycle
lies in a residual graph. This correction cancels the simplicity cost. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

variable {I : Type*} [Fintype I] (D : ℝ) (x : I → ℝ) (b : ℕ → ℝ)

def allowed (i : ℕ) := 1 + traceExcess x i - b i
def eitherRate (i : ℕ) := cycleRate D i * (2*(1 + traceExcess x i)*b i - b i^2)
def firstBan (i : ℕ) :=
  if i < 2 then cycleRate D i * (1 + traceExcess x i) else cycleRate D i * b i
def bothBan (i : ℕ) :=
  if i < 2 then cycleRate D i * (1 + traceExcess x i)^2 else eitherRate D x b i

theorem either_summable (hd : 2 ≤ D) (spec : ∀ i j, |D*x i*x j| < 1)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1 + traceExcess x j)
    (hs : Summable (fun j => cycleRate D j * b j)) :
    Summable (eitherRate D x b) := by
  have hx (i : I) : |x i| ≤ 1 := by
    have h := (le_abs_self _).trans_lt (spec i i)
    nlinarith [sq_abs (x i), mul_le_mul_of_nonneg_right hd (sq_nonneg (x i)), abs_nonneg (x i)]
  have hu (j : ℕ) : 1 + traceExcess x j ≤ 1 + Fintype.card I := by
    apply add_le_add_right
    calc
      _ ≤ ∑ _ : I, (1:ℝ) := sum_le_sum fun i _ =>
        (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
      _ = _ := by simp
  refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_right (2*(1 + (Fintype.card I : ℝ))))
  · intro j
    have hr := zero_le_one.trans (rate_lower hd j)
    obtain ⟨hl,hh⟩ := hb j
    exact mul_nonneg hr (by nlinarith [mul_le_mul_of_nonneg_right hh hl])
  intro j
  unfold eitherRate
  rw [mul_assoc (cycleRate D j)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (rate_lower hd j))
  nlinarith [mul_le_mul_of_nonneg_right (hu j) (hb j).1]

def charge (a : ℕ → ℝ) := ∑ j ∈ range 2, cycleRate D j * a j

private theorem finite_charge (a : ℕ → ℝ) :
    HasSum (fun j => if j < 2 then cycleRate D j * a j else 0) (charge D a) := by
  convert hasSum_sum_of_ne_finset_zero
    (f := fun j => if j < 2 then cycleRate D j * a j else 0)
    (s := range 2) (fun j hj => ite_eq_right (mt mem_range.mpr hj)) using 1
  exact sum_congr rfl fun _ hj => (ite_eq_left (mem_range.mp hj)).symm
  infer_instance

theorem first_sum {A : ℝ} (h : HasSum (fun j => cycleRate D j * b j) A) :
    HasSum (firstBan D x b) (A + charge D (allowed x b)) := by
  refine (h.add (finite_charge D (allowed x b))).congr_fun ?_
  intro j
  unfold firstBan allowed
  split <;> ring

theorem both_sum {B : ℝ} (h : HasSum (eitherRate D x b) B) :
    HasSum (bothBan D x b) (B + charge D (fun j => allowed x b j ^ 2)) := by
  refine (h.add (finite_charge D (fun j => allowed x b j ^ 2))).congr_fun ?_
  intro j
  unfold bothBan allowed eitherRate
  split <;> ring

/-- Only the ratio of the two sharp constants is used. -/
theorem cancel {C₁ C₂ : ℝ} (hC : 0 < C₁)
    (hr : C₂ / C₁^2 = exp (-log (pairDet D x)/2)) (A B : ℝ) :
    (C₁ * exp (-(A + charge D (allowed x b)))) ^ 2 /
      exp (-(∑ i ∈ range 2, cycleRate D i)) * exp (simpleExponent D x b A B) =
    C₂ * exp (-(B + charge D (fun j => allowed x b j ^ 2))) := by
  have he : (∑ i ∈ range 2, cycleRate D i * (traceExcess x i-b i)^2) =
      charge D (fun j => allowed x b j ^ 2) - 2*charge D (allowed x b) +
        ∑ i ∈ range 2, cycleRate D i := by
    simp only [charge, allowed, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [div_eq_iff (by positivity)] at hr
  rw [hr, simpleExponent, he, mul_pow, ← exp_natCast_mul, mul_div_assoc, ← exp_sub,
    mul_assoc, ← exp_add, mul_comm _ (C₁ ^ 2), mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

#print axioms cancel
end Response.Regular.PairingLimit

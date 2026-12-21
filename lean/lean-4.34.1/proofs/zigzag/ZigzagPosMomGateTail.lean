module

public import ZigzagPosMomGate
@[expose] public section

/-! The polynomial is bounded on its useful interval. Outside this
interval a single Laplace test controls its entire positive tail. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def degree (r j : ℕ) := 3^r*3^j*2

theorem finish_range (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    finish^[j] x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hx.1.trans (finish_iter j hx).1.1,(finish_iter j hx).1.2⟩

theorem approx_le (r j : ℕ) {x : ℝ} (hx : |x| ≤ 1) : approx r j x ≤ 1 := by
  unfold approx
  apply pow_le_one₀
  · rcases le_total 0 x with pos|neg
    · have c := finish_range j (boost_iter r (x:=x) ⟨pos,(abs_le.mp hx).2⟩).1
      linarith only [c.1]
    have c := finish_range j (boost_iter r (x:=-x) ⟨neg_nonneg.mpr neg,by linarith [(abs_le.mp hx).1]⟩).1
    rw [odd_iter] at c
    linarith only [c.2]
  rcases le_total 0 x with pos|neg
  · have c := finish_range j (boost_iter r (x:=x) ⟨pos,(abs_le.mp hx).2⟩).1
    linarith only [c.2]
  have c := finish_range j (boost_iter r (x:=-x) ⟨neg_nonneg.mpr neg,by linarith [(abs_le.mp hx).1]⟩).1
  rw [odd_iter] at c
  linarith only [c.1]

theorem approx_close (r j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : (1/4:ℝ) ≤ 2^r*x) :
    1-0.9^j ≤ approx r j x ∧ approx r j (-x) ≤ 0.9^j := by
  obtain ⟨m,q⟩ := boost_iter r hx
  rw [min_eq_left h] at q
  have a := (finish_iter j m).2 q
  have b := finish_range j m
  unfold approx
  rw [odd_iter]
  constructor
  · linarith only [a,sq_nonneg (1-finish^[j] (boost^[r] x))]
  linarith only [a,mul_nonneg b.1 (sub_nonneg.mpr b.2),b.2]

theorem cubic_bound (x M : ℝ) (hm : 2 ≤ M) (h : 2*|x| ≤ M) :
    2*|boost x| ≤ M^3 ∧ 2*|finish x| ≤ M^3 := by
  have a : 4*M ≤ M^3 := by
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm 2) (by linarith : 0 ≤ M)]
  have c := pow_le_pow_left₀ (show 0 ≤ 2*|x| by positivity) h 3
  have h₁ := abs_sub (9*x/4) (27*x^3/16)
  have h₂ := abs_sub (3*x) (x^3)
  norm_num [abs_div,abs_mul,abs_pow] at h₁ h₂
  unfold boost finish
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor <;> linarith only [h₁,h₂,a,c,h,hm]

theorem iter_bound (f : ℝ → ℝ) (hf : ∀ x M : ℝ, 2 ≤ M → 2*|x| ≤ M → 2*|f x| ≤ M^3)
    (r : ℕ) (x M : ℝ) (hm : 2 ≤ M) (h : 2*|x| ≤ M) :
    2*|f^[r] x| ≤ M^(3^r) := by
  induction r with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,pow_one] using h
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul]
    exact hf _ _ (hm.trans (le_self_pow₀ (by linarith) (by positivity))) ih

theorem approx_tail (r j : ℕ) (x M : ℝ) (hm : 2 ≤ M) (h : 2*|x| ≤ M) :
    approx r j x ≤ M^(degree r j) := by
  have a := iter_bound boost (fun x y p q => (cubic_bound x y p q).1) r x M hm h
  have b := iter_bound finish (fun x y p q => (cubic_bound x y p q).2) j _ _
    (hm.trans (le_self_pow₀ (by linarith) (by positivity : 3^r ≠ (0:ℕ)))) a
  have c : 2 ≤ M^(3^r*3^j : ℕ) := hm.trans (le_self_pow₀ (by linarith) (by positivity))
  rw [← pow_mul] at b
  unfold approx degree
  rw [pow_mul M (3^r*3^j) 2,← sq_abs ((1+_)/2)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have a' := abs_add_le 1 (finish^[j] (boost^[r] x))
  rw [abs_one] at a'
  linarith only [a',b,c]

#print axioms approx_tail
end CountGate

end Response.Zigzag.Replica.FibreRepair

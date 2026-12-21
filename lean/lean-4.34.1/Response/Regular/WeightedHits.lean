module

public import Response.Regular.InputHits
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem hit_power {k n w Z : ℝ} (k5 : 5 ≤ k) (hn : 0 ≤ n)
    (mass : w ≤ 2/k) (den : 1/(2*k) ≤ Z) (high : n ≤ 3*k*log k) :
    exp (n*(2*w)) / Z ≤ k^23 := by
  have hk : 0 < k := by linarith
  have a : 0 < Z := lt_of_lt_of_le (by positivity) den
  have u : n*(2*w) ≤ 12*log k := by
    rw [le_div_iff₀ hk] at mass
    apply le_of_mul_le_mul_right _ hk
    nlinarith only [mul_le_mul_of_nonneg_left mass hn,high]
  have v : exp (n*(2*w)) ≤ k^12 := by
    refine (exp_le_exp.mpr u).trans_eq ?_
    simpa only [exp_log hk,Nat.cast_ofNat] using exp_natCast_mul 12 (log k)
  rw [div_le_iff₀ a]
  refine v.trans (le_trans ?_ (mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ k^23)))
  field_simp
  exact (show (2:ℝ) ≤ 5^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) k5 10)

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem output_sum (law : PortLaw ν wordPorts H) (a : Labels C) :
    (∑ x, ν x * outputHits a x) = ((d+1:ℕ):ℝ) * out H a := by
  have h := law (fun b _ => if b = a then 1 else 0)
  rw [Finset.sum_comm (f:=fun b c => H b c * (if b = a then (1:ℝ) else 0))] at h
  simpa [outputHits,out] using h

theorem weighted_hits (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    {a : Labels C} (hard : hardPair a = true)
    (z : TwoWords C d → Fin (d+1) → Option C) (i : Option C) {k : ℝ} (hp : 0 < k)
    (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ))
    (l : k*log k ≤ ((d+1:ℕ):ℝ))
    (moment : (∑ x, ν x * exp (hits i (z x))) ≤ k^23)
    (row : 1/k^40 ≤ out H a) :
    (∑ x, ν x * inputHits a x (z x) i) ≤ ((d+1:ℕ):ℝ) * (129/k * out H a) := by
  let n := ((d+1:ℕ):ℝ)
  have g (x) : ν x * inputHits a x (z x) i ≤
      128/k * (ν x * outputHits a x) + n/k^64 * (ν x * exp (hits i (z x))) := by
    exact (mul_le_mul_of_nonneg_left (input_hit_cap x hard (z x) i hp hd l) (pos x)).trans_eq
      (by unfold n; ring)
  have w := Finset.sum_le_sum (s:=Finset.univ) fun x _ => g x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,output_sum law] at w
  have nn : 0 < n := by unfold n; positivity
  refine w.trans (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left moment
    (show 0 ≤ n/k^64 by positivity))) ?_)
  have h : n/k^64 * k^23 = n/k * (1/k^40) := by field_simp
  rw [h]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left row
    (show 0 ≤ n/k by positivity))) ?_
  unfold n
  exact le_of_eq (by ring)

end Response.Regular

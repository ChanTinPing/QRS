module

public import Response.Regular.HardOrigin
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def inputHits (a : Labels C) (x : TwoWords C d) (z : Fin (d+1) → Option C) (i : Option C) :=
  ∑ j, if (wordPorts x j).1 = a then if z j = i then (1:ℝ) else 0 else 0

theorem input_hit_cap (x : TwoWords C d) {a : Labels C}
    (hard : hardPair a = true) (z : Fin (d+1) → Option C) (i : Option C)
    {k : ℝ} (hp : 0 < k)
    (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ))
    (l : k*log k ≤ ((d+1:ℕ):ℝ)) :
    inputHits a x z i ≤ 128/k * outputHits a x + ((d+1:ℕ):ℝ)/k^64 * exp (hits i z) := by
  have e : inputHits a x z i ≤ hits i z := Finset.sum_le_sum fun j _ => by
    split <;> split <;> norm_num
  have o : 0 ≤ outputHits a x := Finset.sum_nonneg fun j _ => by split <;> norm_num
  by_cases b : hits i z ≤ 64*log k
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    by_cases g : centres x = a
    · have s := output_many x hd
      rw [g] at s
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith only [s,l,mul_le_mul_of_nonneg_right (e.trans b) hp.le]
    · have u (j : Fin (d+1)) : (wordPorts x j).1 ≠ a := fun p => g (hard_origin x hard j p)
      simp only [inputHits,u,ite_false,Finset.sum_const_zero]
      positivity
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have t : k^64 ≤ exp (hits i z) := by
      calc
        _ = exp ((64:ℝ)*log k) := by
          simpa only [exp_log hp,Nat.cast_ofNat] using (exp_natCast_mul 64 (log k)).symm
        _ ≤ _ := exp_le_exp.mpr (not_le.mp b).le
    have v : hits i z ≤ ((d+1:ℕ):ℝ) := by
      refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => (1:ℝ)) ?_) ?_
      · intro j _
        split <;> norm_num
      · simp
    refine (e.trans v).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)

end Response.Regular

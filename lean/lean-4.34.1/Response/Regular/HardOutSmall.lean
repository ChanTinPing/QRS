module

public import Response.Regular.WeightedHits
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem hard_out_le (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (a : Labels C) (ha : hardPair a = true) :
    out H a ≤ fiber centres ν a := by
  apply le_of_mul_le_mul_left _ (show 0 < ((d+1:ℕ):ℝ) by positivity)
  rw [← output_sum law,fiber,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : centres x = a
  · rw [ite_eq_left h,mul_comm _ (ν x)]
    apply mul_le_mul_of_nonneg_left _ (pos x)
    have u : (∑ _ : Fin (d+1), (1:ℝ)) = ((d+1:ℕ):ℝ) := by simp
    rw [← u]
    exact Finset.sum_le_sum fun i _ => by split <;> norm_num
  · have u (i : Fin (d+1)) : (wordPorts x i).1 ≠ a := fun e => h (hard_origin x ha i e)
    simp [outputHits,h,u]

theorem hard_out_small (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    {η : ℝ} (tiny : η ≤ 1/10^13)
    (hk : 2 ≤ (Fintype.card C:ℝ))
    (cut : ∀ i j, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1))
    (i j : Option C) (hi : i ∈ hardSet C) (hj : j ∈ hardSet C) :
    out H (i,j) ≤ (1/10^12)/(Fintype.card C:ℝ) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
  refine (hard_out_le law pos _ (by simp [hardPair])).trans ((cut i j).trans ?_)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [hk,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]

end Response.Regular

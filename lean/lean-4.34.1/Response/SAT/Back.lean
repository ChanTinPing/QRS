module

public import Response.SAT.Scale
@[expose] public section
open Finset
noncomputable section
namespace Response.SAT.Disk
variable {ι : Type} [Fintype ι]
variable {c u v : ι → ℝ} {a b k : ℝ}

theorem backward_le (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (hk : 0 ≤ k) :
    pair c c (fun i j => backward k (u i) (v i) (u j) (v j)) ≤ stdNorm c u v := by
  apply le_trans _ (aux_le hc hu hv)
  rcases hk.eq_or_lt with h|h
  · subst k
    simp only [pair,backward,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,sum_const_zero]
    exact aux_pos (fun i => (hu i).1) (fun i => (hv i).1) c
  let d := fun i => c i*weight k (u i) (v i)
  let x := fun i => invChange k (u i)
  let y := fun i => invChange k (v i)
  have hx : ∀ i, 0 < Sum.elim u x i := by
    rintro (i|i)
    · exact (hu i).1
    exact one_div_pos.mpr (mul_pos h (hu i).1)
  have hy : ∀ i, 0 < Sum.elim v y i := by
    rintro (i|i)
    · exact (hv i).1
    exact one_div_pos.mpr (mul_pos h (hv i).1)
  have ht := cross aux_sym (aux_pos hx hy) c d
  have he : pair d d (fun i j => aux (x i) (y i) (x j) (y j)) = auxNorm c u v := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [d,x,y]
    rw [← inv_self h (hu i).1 (hv i).1 (hu j).1 (hv j).1]
    ring
  have hg : pair c d (fun i j => aux (u i) (v i) (x j) (y j)) =
      pair c c (fun i j => backward k (u i) (v i) (u j) (v j)) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [d,x,y]
    rw [← inv_cross h (hu j).1 (hv j).1]
    ring
  rw [hg,he] at ht
  unfold auxNorm at ht ⊢
  linarith

end Response.SAT.Disk
#print axioms Response.SAT.Disk.backward_le

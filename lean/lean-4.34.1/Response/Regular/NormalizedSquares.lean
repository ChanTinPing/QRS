module

public import Response.Regular.NormalizedGroupSq
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C]

theorem normalized_squares {x P : Labels C → ℝ} {D k : ℝ}
    (hk : 0 < k) (size : (Fintype.card (Option C):ℝ) ≤ 2*k)
    (n : ∑ i, P i = 1) (np : ∀ i, 0 ≤ P i)
    (rows : ∀ i, (∑ j, P (i,j)) ≤ 4/k)
    (cols : ∀ j, (∑ i, P (i,j)) ≤ 4/k)
    (floor : 1/16 ≤ ∑ i, x i)
    (l : lineSquare (x-P) ≤ 16*D) (r : colSquare (x-P) ≤ 16*D)
    (c : tableSquare (x-P) ≤ 4*D) :
    let f := normalized x - P
    lineSquare f ≤ 73728*D ∧ colSquare f ≤ 73728*D ∧ tableSquare f ≤ 73728*D := by
  intro f
  have e (i) : (∑ j, x j)*normalized x i = x i :=
    by unfold normalized; have h : 0 < ∑ j, x j := by linarith
       field_simp
  have u : (∑ i, ∑ j, P (i,j)) = 1 := by rw [← Fintype.sum_prod_type]; exact n
  have v : (∑ j, ∑ i, P (i,j)) = 1 := Finset.sum_comm.trans u
  simp only [lineSquare,colSquare,Pi.sub_apply,Finset.sum_sub_distrib] at l r
  have s := mass_shift_sq (x := fun i => ∑ j, x (i,j)) (P := fun i => ∑ j, P (i,j)) size u l
  rw [← Fintype.sum_prod_type] at s
  have cap (x : Labels C) : P x ≤ 4/k :=
    (Finset.single_le_sum (f := fun j => P (x.1,j)) (fun _ _ => np _)
      (Finset.mem_univ x.2)).trans (rows x.1)
  have d := (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg ((x-P) i))).trans c
  refine ⟨?_,?_,?_⟩
  · simp only [lineSquare,f,Pi.sub_apply,Finset.sum_sub_distrib]
    exact normalized_group_sq hk u (fun _ => Finset.sum_nonneg fun _ _ => np _)
      rows floor s l (fun _ => by simp only [Finset.mul_sum,e])
  · simp only [colSquare,f,Pi.sub_apply,Finset.sum_sub_distrib]
    exact normalized_group_sq hk v (fun _ => Finset.sum_nonneg fun _ _ => np _)
      cols floor s r (fun _ => by simp only [Finset.mul_sum,e])
  · exact normalized_group_sq hk n np cap floor s (c.trans (by linarith)) e

end Response.Regular

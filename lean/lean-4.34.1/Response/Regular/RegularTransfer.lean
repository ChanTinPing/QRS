module

public import Response.Regular.InputFloor
public import Response.Regular.RestrictedSquares
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k e : ℝ}
variable {a : Labels C} {g w : Labels C → ℝ}

theorem regular_rows_iff {b h : ℝ} :
    RegularInput a g b h ↔
      (∀ x, 0 ≤ g x) ∧ (∑ x, g x = 1) ∧
      (∀ i ∈ alternatives a.1, b ≤ ∑ j, g (i,j)) ∧
      (∀ j ∈ alternatives a.2, b ≤ ∑ i, g (i,j)) ∧
      (∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2, g (i,j) ≤ h) := by
  have r (i : Option C) : (∑ x : Labels C, if x.1 = i then g x else 0) = ∑ j, g (i,j) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp
  have c (j : Option C) : (∑ x : Labels C, if x.2 = j then g x else 0) = ∑ i, g (i,j) := by
    rw [Fintype.sum_prod_type]
    simp
  simp only [RegularInput,r,c]

theorem regular_transfer (hk : 0 < k)
    (n : ∀ x, 0 ≤ g x) (unit : ∑ x, g x = 1)
    (ref : RegularInput a w ((1-1/10000000)/k) ((1/10^10)/k))
    (small : e ≤ (1/10^20)/k) (dist : distSq g w ≤ 64*e) :
    RegularInput a g ((1-1/1000000)/k) ((1/10^9)/k) := by
  obtain ⟨nw,_,l,r,c⟩ := regular_rows_iff.mp ref
  refine regular_rows_iff.mpr ⟨n,unit,?_,?_,?_⟩
  · intro i hi
    have d := (hellinger_marginal g w n nw).trans dist
    refine input_mass_floor hk (Finset.sum_nonneg fun _ _ => n _)
      (Finset.sum_nonneg fun _ _ => nw _) (l i hi) small ?_
    exact (Finset.single_le_sum (fun j _ => sq_nonneg
      (√(∑ b, g (j,b))-√(∑ b, w (j,b)))) (Finset.mem_univ i)).trans d
  · intro j hj
    have d := (dist_column g w n nw).trans dist
    refine input_mass_floor hk (Finset.sum_nonneg fun _ _ => n _)
      (Finset.sum_nonneg fun _ _ => nw _) (r j hj) small ?_
    exact (Finset.single_le_sum (fun i _ => sq_nonneg
      (√(∑ b, g (b,i))-√(∑ b, w (b,i)))) (Finset.mem_univ j)).trans d
  · intro i hi j hj
    refine input_cell_cap hk (n _) (nw _) (c i hi j hj) small ?_
    exact (Finset.single_le_sum (fun x _ => sq_nonneg (√(g x)-√(w x)))
      (Finset.mem_univ (i,j))).trans dist

end Response.Regular

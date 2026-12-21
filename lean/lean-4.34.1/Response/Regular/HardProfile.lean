module

public import Response.Regular.RestrictedSquares
public import Response.Regular.NormalizedSquares
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def hardLines (g : Labels C → ℝ) (U : ℝ) : Prop :=
  ∀ i ∈ hardSet C, (∑ j, g (i,j)) ≤ U ∧ (∑ j, g (j,i)) ≤ U

def squareProfile (f : Labels C → ℝ) (L V : ℝ) : Prop :=
  (∑ i ∈ hardSet C, (∑ j, f (i,j))^2) ≤ L ∧
  (∑ j ∈ hardSet C, (∑ i, f (i,j))^2) ≤ L ∧
  (∑ i ∈ hardSet C, ∑ j ∈ hardSet C, (f (i,j))^2) ≤ L ∧
  tableSquare f ≤ V

theorem hard_profile {g w P : Labels C → ℝ} {e D U : ℝ}
    (ng : ∀ i, 0 ≤ g i) (nw : ∀ i, 0 ≤ w i)
    (gu : ∑ i, g i = 1) (wu : ∑ i, w i = 1) (hu : 0 ≤ U)
    (gc : hardLines g U) (wc : hardLines w U)
    (dist : distSq g w ≤ 64*e)
    (l : lineSquare (w-P) ≤ 73728*D) (r : colSquare (w-P) ≤ 73728*D)
    (c : tableSquare (w-P) ≤ 73728*D) :
    squareProfile (g-P) (512*U*e + 147456*D) (512*1*e + 147456*D) := by
  have cap (f : Labels C → ℝ) (n : ∀ i, 0 ≤ f i) (h : hardLines f U)
      (x) (hx : x ∈ hardSet C ×ˢ hardSet C) : f x ≤ U :=
    (Finset.single_le_sum (f := fun i => f (x.1,i)) (fun _ _ => n _)
      (Finset.mem_univ x.2)).trans (h _ (Finset.mem_product.mp hx).1).1
  simp only [lineSquare,colSquare,Pi.sub_apply,Finset.sum_sub_distrib] at l r
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    exact restricted_squares (hardSet C)
      (fun _ => Finset.sum_nonneg fun _ _ => ng _) (fun _ => Finset.sum_nonneg fun _ _ => nw _)
      hu (fun i h => (gc i h).1) (fun i h => (wc i h).1)
      ((hellinger_marginal g w ng nw).trans dist) l
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    exact restricted_squares (hardSet C)
      (fun _ => Finset.sum_nonneg fun _ _ => ng _) (fun _ => Finset.sum_nonneg fun _ _ => nw _)
      hu (fun i h => (gc i h).2) (fun i h => (wc i h).2)
      ((dist_column g w ng nw).trans dist) r
  · simpa only [Pi.sub_apply,Finset.sum_product] using restricted_squares
      (hardSet C ×ˢ hardSet C) ng nw hu (cap g ng gc) (cap w nw wc) dist (P := P) (D := D) c
  · exact restricted_squares Finset.univ ng nw (by norm_num : (0:ℝ) ≤ 1)
      (fun i hi => (Finset.single_le_sum (fun j _ => ng j) hi).trans_eq gu)
      (fun i hi => (Finset.single_le_sum (fun j _ => nw j) hi).trans_eq wu) dist c

end Response.Regular

module

public import Response.Regular.RegularSegment
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k e : ℝ}

def deficient (S : Finset (Option C)) (f : Option C → ℝ) (k : ℝ) :=
  S.filter fun i => f i < (9/10)/k

omit [DecidableEq C] in
theorem deficit_count (hk : 0 < k) (S : Finset (Option C)) {x y : Option C → ℝ}
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (floor : ∀ i ∈ S, (1-1/10000000)/k ≤ y i)
    (d : distSq x y ≤ 64*e) :
    ((deficient S x k).card:ℝ) ≤ 64000*k*e := by
  have h (i) (hi : i ∈ deficient S x k) :
      (1/1000)/k ≤ (√(x i)-√(y i))^2 := by
    obtain ⟨s,m⟩ := Finset.mem_filter.mp hi
    have r := root_floor (nx i) (ny i) (by norm_num : (0:ℝ) < 1/20)
    have f := (div_le_iff₀ hk).mp (floor i s)
    rw [lt_div_iff₀ hk] at m
    rw [div_le_iff₀ hk]
    linarith only [m,f,mul_le_mul_of_nonneg_right r hk.le]
  have u := (Finset.sum_le_sum h).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans d)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hk] at u
  linarith only [u]

def scarce (a : Labels C) (g : Labels C → ℝ) (k : ℝ) :=
  (deficient (alternatives a.1) (fun i => ∑ j, g (i,j)) k).card +
  (deficient (alternatives a.2) (fun j => ∑ i, g (i,j)) k).card

theorem scarce_bound (hk : 0 < k) {a : Labels C} {g w : Labels C → ℝ}
    (n : ∀ x, 0 ≤ g x)
    (ref : RegularInput a w ((1-1/10000000)/k) ((1/10^10)/k))
    (dist : distSq g w ≤ 64*e) :
    (scarce a g k:ℝ) ≤ 128000*k*e := by
  obtain ⟨nw,_,l,r,_⟩ := regular_rows_iff.mp ref
  have x := deficit_count hk _ (fun i => Finset.sum_nonneg fun j _ => n (i,j))
    (fun i => Finset.sum_nonneg fun j _ => nw (i,j)) l ((hellinger_marginal g w n nw).trans dist)
  have y := deficit_count hk _ (fun j => Finset.sum_nonneg fun i _ => n (i,j))
    (fun j => Finset.sum_nonneg fun i _ => nw (i,j)) r ((dist_column g w n nw).trans dist)
  rw [scarce,Nat.cast_add]
  linarith only [x,y]

end Response.Regular

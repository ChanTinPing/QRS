module

public import CriticalQueryTrueResidualForestActualHoleMean
public import CriticalQueryTrueResidualForestSliceVariance
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def ForestGoodHoleRows (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (p E : ℝ) : Prop :=
  ∀ z∈S,let H := residualClosedHole G R (S.erase z)
    ∀ x∈H,|(∑ y∈H,forestAdjMatrix G x y)-p*(H.card:ℝ)|≤E

/-- A variance estimate for the real signed hole-density statistic.
The only stochastic input is the original-slice probability of a bad
one-omission row corridor, not a uniform conditional row hypothesis. -/
theorem forest_actual_hole_density_variance (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D : ℕ) (hk : k≤R.card) (p E : ℝ) (hp : 0≤p) (hE : 0≤E)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y) :
    let c := (D:ℝ)+1
    let W (e : ℝ) := 2*(2*c*e+2*c+p*c^2)
    let f := fun S=>forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p
    let bad (S : Finset V) : ℝ := if ForestGoodHoleRows G R S p E then 0 else 1
    forestSliceVariance R k f ≤
      (k:ℝ)*((W E)^2/2+(W ((D:ℝ)+p*(R.card:ℝ)))^2*sliceMean R k bad) := by
  classical
  dsimp only
  let c := (D:ℝ)+1
  let W (e : ℝ) := 2*(2*c*e+2*c+p*c^2)
  let f := fun S=>forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p
  let bad (S : Finset V) : ℝ := if ForestGoodHoleRows G R S p E then 0 else 1
  change forestSliceVariance R k f≤(k:ℝ)*((W E)^2/2+(W ((D:ℝ)+p*(R.card:ℝ)))^2*sliceMean R k bad)
  refine forest_fixed_slice_variance_exception k R hk f bad ((W E)^2)
    ((W ((D:ℝ)+p*(R.card:ℝ)))^2) (sq_nonneg _) (sq_nonneg _)
    (fun S=>by unfold bad; split <;> norm_num) ?_
  intro T x y hT hkT hx hy hnx hny
  let H := residualClosedHole G R T
  have hSwap (e : ℝ) (he : 0≤e)
      (hRows : ∀ z∈H,|(∑ w∈H,forestAdjMatrix G z w)-p*(H.card:ℝ)|≤e) :
      |f (insert x T)-f (insert y T)|≤W e := by
    have hX := forest_actual_hole_signed_insert G R T x p e hp he D (hDeg x hx) (hStar x) hRows
    have hY := forest_actual_hole_signed_insert G R T y p e hp he D (hDeg y hy) (hStar y) hRows
    let g := forestAdjacencyDiscrepancy H (forestAdjMatrix G) p
    have hX' : |f (insert x T)-g|≤2*c*e+2*c+p*c^2 := by
      rw [abs_sub_comm]
      exact hX
    have hY' : |g-f (insert y T)|≤2*c*e+2*c+p*c^2 := hY
    exact (abs_sub_le _ _ _).trans ((add_le_add hX' hY').trans_eq (by unfold W; ring))
  by_cases hgood : ForestGoodHoleRows G R (insert x T) p E
  · have hg := hgood x (mem_insert_self _ _)
    rw [erase_insert hnx] at hg
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (hSwap E hE hg) 2
    rw [sq_abs] at hSq
    exact hSq.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (add_nonneg (by unfold bad; split <;> norm_num) (by unfold bad; split <;> norm_num))))
  · have hE' : 0≤(D:ℝ)+p*(R.card:ℝ) := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hp (Nat.cast_nonneg _))
    have hAll (z : V) (hz : z∈H) :
        |(∑ w∈H,forestAdjMatrix G z w)-p*(H.card:ℝ)|≤(D:ℝ)+p*(R.card:ℝ) := by
      have hzR : z∈R := (mem_sdiff.mp hz).1
      have hNon (w : V) : 0≤forestAdjMatrix G z w := by unfold forestAdjMatrix; split <;> norm_num
      have hSum : (∑ w∈H,forestAdjMatrix G z w)≤(D:ℝ) := by
        refine (sum_le_sum_of_subset_of_nonneg (show H⊆R from sdiff_subset) (fun w _ _=>hNon w)).trans ?_
        rw [forest_adj_degree_card]
        exact_mod_cast hDeg z hzR
      have hpR := mul_le_mul_of_nonneg_left (show (H.card:ℝ)≤(R.card:ℝ) by
        exact_mod_cast card_le_card (show H⊆R from sdiff_subset)) hp
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sum_nonneg (fun w _=>hNon w)),abs_of_nonneg (mul_nonneg hp (Nat.cast_nonneg _))]
        exact add_le_add hSum hpR)
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (hSwap _ hE' hAll) 2
    rw [sq_abs] at hSq
    refine hSq.trans ?_
    have hb : 1≤bad (insert x T)+bad (insert y T) := by
      unfold bad
      rw [ite_eq_right hgood]
      split <;> norm_num
    have hb' : (W ((D:ℝ)+p*(R.card:ℝ)))^2≤
        (W ((D:ℝ)+p*(R.card:ℝ)))^2*(bad (insert x T)+bad (insert y T)) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hb (sq_nonneg (W ((D:ℝ)+p*(R.card:ℝ)))))
    exact hb'.trans (le_add_of_nonneg_left (sq_nonneg _))

end
end JSP960.CriticalQuery.FixedSample


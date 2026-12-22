module

public import CriticalQueryTrueResidualForestActualHoleDensity
public import CriticalQueryTrueResidualForestActualHoleMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestHolePairRoster (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x y : V) : Finset V :=
  forestHoleExclusion G R x∩forestHoleExclusion G R y

def forestHolePairMass (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (k : ℕ)
    (x y : V) : ℝ :=
  ((forestHolePairRoster G R x y).card.choose k:ℝ)/(R.card.choose k:ℝ)

theorem forest_hole_pair_survival_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) (x y : V) (hx : x∈R) (hy : y∈R) :
    sliceMean R k (fun S=>if x∈residualClosedHole G R S ∧ y∈residualClosedHole G R S then 1 else 0)=
      forestHolePairMass G R k x y := by
  classical
  let U := forestHolePairRoster G R x y
  have hU : U⊆R :=
    (inter_subset_left : U⊆forestHoleExclusion G R x).trans
      ((sdiff_subset : R.erase x \ R.filter (G.Adj x)⊆R.erase x).trans (erase_subset _ _))
  have hF : (R.powersetCard k).filter
      (fun S=>x∈residualClosedHole G R S ∧ y∈residualClosedHole G R S)=U.powersetCard k := by
    ext S
    constructor
    · intro h
      obtain ⟨hs,hx',hy'⟩ := mem_filter.mp h
      obtain ⟨hSR,hK⟩ := mem_powersetCard.mp hs
      have hX := ((forest_in_hole_iff_avoid G R R S hSR x).mp hx').2
      have hY := ((forest_in_hole_iff_avoid G R R S hSR y).mp hy').2
      exact mem_powersetCard.mpr ⟨fun z hz=>mem_inter.mpr ⟨hX hz,hY hz⟩,hK⟩
    · intro hs
      obtain ⟨hSU,hK⟩ := mem_powersetCard.mp hs
      have hSR := hSU.trans hU
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSR,hK⟩,
        (forest_in_hole_iff_avoid G R R S hSR x).mpr ⟨hx,fun z hz=>(mem_inter.mp (hSU hz)).1⟩,
        (forest_in_hole_iff_avoid G R R S hSR y).mpr ⟨hy,fun z hz=>(mem_inter.mp (hSU hz)).2⟩⟩
  unfold sliceMean forestHolePairMass
  rw [←sum_filter,hF,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_powersetCard]

theorem forest_hole_signed_mean_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) (p : ℝ) :
    sliceMean R k (fun S=>forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p)=
      ∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*forestHolePairMass G R k x y := by
  classical
  have hPoint (S : Finset V) : forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p=
      ∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*
        (if x∈residualClosedHole G R S ∧ y∈residualClosedHole G R S then 1 else 0) := by
    let H := residualClosedHole G R S
    have hH : H⊆R := sdiff_subset
    have he : R.filter (fun x=>x∈H)=H := by rw [filter_mem_eq_inter,inter_eq_right.mpr hH]
    have hInn : ∀ x, (∑ y∈R,(forestAdjMatrix G x y-p)*(if x∈H ∧ y∈H then 1 else 0))=
      if x∈H then ∑ y∈H,(forestAdjMatrix G x y-p) else 0 := by
      intro x
      by_cases hx : x∈H
      · simp only [hx,true_and,ite_true,mul_ite,mul_one,mul_zero,←sum_filter,he]
      · simp [hx]
    change forestAdjacencyDiscrepancy H (forestAdjMatrix G) p=
      ∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*(if x∈H ∧ y∈H then 1 else 0)
    simp only [hInn,←sum_filter,he,forestAdjacencyDiscrepancy,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  simp_rw [hPoint,sliceMean_sum,sliceMean_smul]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [forest_hole_pair_survival_exact G R k x y hx hy]

theorem forest_hole_pair_mass_unit_interval (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) (x y : V) (hx : x∈R) (hy : y∈R) (hk : k≤R.card) :
    0≤forestHolePairMass G R k x y ∧ forestHolePairMass G R k x y≤1 := by
  rw [←forest_hole_pair_survival_exact G R k x y hx hy]
  refine ⟨?_,?_⟩
  · unfold sliceMean
    exact div_nonneg (sum_nonneg (fun S _=>by split <;> norm_num)) (Nat.cast_nonneg _)
  · calc
      _ ≤ sliceMean R k (fun _=>1) := by
        refine sliceMean_mono _ _ _ _ (fun S=>?_ )
        split <;> norm_num
      _ = _ := sliceMean_const R k hk 1

/-- The diagonal requires no codegree estimate: any two unit-mass
numbers differ by at most one, and the signed diagonal coefficient is
just -p. Off-diagonal error is paid against the actual edge mass. -/
theorem forest_hole_signed_mean_product_approx (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) (hk : k≤R.card) (p ε : ℝ) (hp : 0≤p) (hε : 0≤ε)
    (f : V→ℝ) (hf : ∀ x∈R,0≤f x ∧ f x≤1)
    (hPair : ∀ x∈R,∀ y∈R,x≠y → |forestHolePairMass G R k x y-f x*f y|≤ε) :
    |sliceMean R k (fun S=>forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p)-
      (∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*f x*f y)|≤
      p*(R.card:ℝ)+ε*((∑ x∈R,∑ y∈R,forestAdjMatrix G x y)+p*(R.card:ℝ)^2) := by
  classical
  rw [forest_hole_signed_mean_exact,←sum_sub_distrib]
  have hAtom (x y : V) (hx : x∈R) (hy : y∈R) :
      |(forestAdjMatrix G x y-p)*(forestHolePairMass G R k x y-f x*f y)|≤
        (if x=y then p else 0)+ε*(forestAdjMatrix G x y+p) := by
    by_cases he : x=y
    · subst y
      have hf1 : f x*f x ≤ 1 :=
        (mul_le_of_le_one_right (hf x hx).1 (hf x hx).2).trans (hf x hx).2
      have hQ := forest_hole_pair_mass_unit_interval G R k x x hx hx hk
      have hDiff : |forestHolePairMass G R k x x-f x*f x|≤1 := abs_le.mpr
        ⟨by linarith only [hQ.1,hf1],by linarith only [hQ.2,mul_nonneg (hf x hx).1 (hf x hx).1]⟩
      rw [forestAdjMatrix,ite_eq_right (G.loopless.irrefl x),zero_sub,abs_mul,abs_neg,abs_of_nonneg hp,ite_eq_left rfl,zero_add]
      exact (mul_le_mul_of_nonneg_left hDiff hp).trans (by nlinarith only [mul_nonneg hε hp])
    · have hA : 0≤forestAdjMatrix G x y := by unfold forestAdjMatrix; split <;> norm_num
      have hB : |forestAdjMatrix G x y-p|≤forestAdjMatrix G x y+p := by
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hA,abs_of_nonneg hp])
      rw [abs_mul,ite_eq_right he,zero_add,mul_comm ε]
      exact mul_le_mul hB (hPair x hx y hy he) (abs_nonneg _) (add_nonneg hA hp)
  have hEq : (∑ x∈R,((∑ y∈R,(forestAdjMatrix G x y-p)*forestHolePairMass G R k x y)-
        (∑ y∈R,(forestAdjMatrix G x y-p)*f x*f y)))=
      ∑ x∈R,∑ y∈R,(forestAdjMatrix G x y-p)*(forestHolePairMass G R k x y-f x*f y) := by
    apply sum_congr rfl
    intro x _
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun y _=>by ring)
  rw [hEq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x∈R,∑ y∈R,((if x=y then p else 0)+ε*(forestAdjMatrix G x y+p)) := by
      apply sum_le_sum
      intro x hx
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y hy=>hAtom x y hx hy))
    _ = _ := by
      have hDiag (x : V) (hx : x∈R) : (∑ y∈R,if x=y then p else 0)=p := by
        rw [sum_eq_single x]
        · simp
        · intro b _ hb
          rw [ite_eq_right (Ne.symm hb)]
        · intro h
          exact (h hx).elim
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,←mul_assoc]
      have hh : (∑ x∈R,∑ y∈R,if x=y then p else 0)=(R.card:ℝ)*p := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_congr rfl hDiag
      rw [hh]
      ring

end
end JSP960.CriticalQuery.FixedSample


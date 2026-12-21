module

public import CriticalQueryTrueResidualForestNativeRingLong
public import CriticalQueryTrueResidualForestSixthMass
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_walk_trace_six_eq_mass (H : Finset V) (A : V→V→ℝ) :
    forestWalkTrace H A 6=forestClosedSixMass H A := by
  have hAtom (x : V) (hx : x∈H) :
      forestKernelIterate H A (forestPointAtom x) 3=(fun y=>forestKernelCube H A y x) := by
    funext y
    rw [←forest_kernel_cube_apply]
    simp [forestKernelApply,forestPointAtom,mul_ite,hx,sum_ite_eq']
  unfold forestWalkTrace forestClosedSixMass
  apply sum_congr rfl
  intro x hx
  rw [show (6:ℕ)=3+3 by decide,forest_kernel_iterate_time_add,hAtom x hx,←forest_kernel_cube_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem forest_hole_six_mass_mono (H R : Finset V) (hHR : H⊆R) (A : V→V→ℝ)
    (hA : ∀ x y,0≤A x y) :
    forestClosedSixMass (univ : Finset H) (fun (x y : H)=>A x y) ≤ forestClosedSixMass R A := by
  rw [forest_closed_six_explicit,forest_closed_six_explicit]

  let f (x y w z u v : V) := A x u * A u v * A v y * A y w * A w z * A z x
  have ht : (∑ x : H,∑ y : H,∑ w : H,∑ z : H,∑ u : H,∑ v : H,f x y w z u v)
      = ∑ x∈H,∑ y∈H,∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v := by
    calc
      _ = ∑ x : H,∑ y : H,∑ w : H,∑ z : H,∑ u : H,∑ v∈H,f x y w z u v := by
        apply sum_congr rfl
        intro x h0
        apply sum_congr rfl
        intro y h1
        apply sum_congr rfl
        intro w h2
        apply sum_congr rfl
        intro z h3
        apply sum_congr rfl
        intro u h4
        exact sum_coe_sort H (fun v=>f x y w z u v)
      _ = ∑ x : H,∑ y : H,∑ w : H,∑ z : H,∑ u∈H,∑ v∈H,f x y w z u v := by
        apply sum_congr rfl
        intro x h0
        apply sum_congr rfl
        intro y h1
        apply sum_congr rfl
        intro w h2
        apply sum_congr rfl
        intro z h3
        exact sum_coe_sort H (fun u=>∑ v∈H,f x y w z u v)
      _ = ∑ x : H,∑ y : H,∑ w : H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v := by
        apply sum_congr rfl
        intro x h0
        apply sum_congr rfl
        intro y h1
        apply sum_congr rfl
        intro w h2
        exact sum_coe_sort H (fun z=>∑ u∈H,∑ v∈H,f x y w z u v)
      _ = ∑ x : H,∑ y : H,∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v := by
        apply sum_congr rfl
        intro x h0
        apply sum_congr rfl
        intro y h1
        exact sum_coe_sort H (fun w=>∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v)
      _ = ∑ x : H,∑ y∈H,∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v := by
        apply sum_congr rfl
        intro x h0
        exact sum_coe_sort H (fun y=>∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v)
      _ = ∑ x∈H,∑ y∈H,∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v := by
        exact sum_coe_sort H (fun x=>∑ y∈H,∑ w∈H,∑ z∈H,∑ u∈H,∑ v∈H,f x y w z u v)
  change (∑ x : H,∑ y : H,∑ w : H,∑ z : H,∑ u : H,∑ v : H,f x y w z u v)
    ≤ ∑ x∈R,∑ y∈R,∑ w∈R,∑ z∈R,∑ u∈R,∑ v∈R,f x y w z u v
  rw [ht]
  iterate 6
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hHR ?_)
    swap
    · intro x hx hx'
      repeat' apply sum_nonneg; intro y hy
      unfold f
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hA _ _) (hA _ _)) (hA _ _)) (hA _ _)) (hA _ _)) (hA _ _)
    intro x hx
  exact le_rfl

omit [Fintype V] in
theorem forest_perron_six_trace_from_host (H R : Finset V) (hHR : H⊆R) (A : V→V→ℝ)
    (lam : ℝ) (φ : H→ℝ) (hA : ∀ x y,0≤A x y)
    (hLam : 0<lam) (hφ : ∀ x,0<φ x) :
    forestWalkTrace univ (forestPerronTransition (fun (x y : H)=>A x y) lam φ) 6 ≤
      forestClosedSixMass R A / lam^6 := by
  let B := fun (x y : H)=>A x y
  let P := forestPerronTransition B lam φ
  have hEq : forestWalkTrace univ B 6=lam^6*forestWalkTrace univ P 6 := by
    rw [show (6:ℕ)=5+1 by decide,←forest_all_cyclic_tape_trace B,←forest_all_cyclic_tape_trace P,mul_sum]
    exact sum_congr rfl (fun g _=>forest_perron_cycle_weight B lam φ hLam.ne' (fun x=>(hφ x).ne') g)
  change forestWalkTrace univ P 6≤_
  apply (le_div_iff₀ (pow_pos hLam 6)).mpr
  rw [mul_comm,←hEq,forest_walk_trace_six_eq_mass]
  exact forest_hole_six_mass_mono H R hHR A hA

#print axioms forest_perron_six_trace_from_host
end
end JSP960.CriticalQuery.FixedSample

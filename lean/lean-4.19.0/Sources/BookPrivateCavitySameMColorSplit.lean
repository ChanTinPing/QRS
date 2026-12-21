module

public import BookPrivateCavitySameMC4Correction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def orderedColorKernel (A : V → V → ℝ) (L : V → V → V → V → ℝ) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,
    if distinctCycle u v x y then (A u x-A v x)*(A u y-A v y)*L u v x y else 0

noncomputable def orderedColorSame (A : V → V → ℝ) (L : V → V → V → V → ℝ) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,
    if distinctCycle u v x y then A u x*A u y*L u v x y else 0

noncomputable def orderedColorOpp (A : V → V → ℝ) (L : V → V → V → V → ℝ) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,
    if distinctCycle u v x y then A u x*A v y*L u v x y else 0

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_swap_roots (u v x y : V) :
    distinctCycle u v x y ↔ distinctCycle v u x y := by
  simp only [distinctCycle,ne_eq]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨Ne.symm h1,h4,h5,h2,h3,h6⟩

theorem orderedColor_swap_roots (f : V→V→V→V→ℝ) :
    (∑ u,∑ v,∑ x,∑ y, if distinctCycle u v x y then f v u x y else 0) =
      ∑ u,∑ v,∑ x,∑ y, if distinctCycle u v x y then f u v x y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [distinctCycle_swap_roots v u]

theorem orderedColorKernel_eq (A : V → V → ℝ) (L : V → V → V → V → ℝ)
    (h : ∀ u v x y,L u v x y=L v u x y) :
    orderedColorKernel A L=2*orderedColorSame A L-2*orderedColorOpp A L := by
  have hp (u v x y : V) :
    (if distinctCycle u v x y then (A u x-A v x)*(A u y-A v y)*L u v x y else 0) =
       (if distinctCycle u v x y then A u x*A u y*L u v x y else 0)
       +(if distinctCycle u v x y then A v x*A v y*L v u x y else 0)
       -(if distinctCycle u v x y then A u x*A v y*L u v x y else 0)
       -(if distinctCycle u v x y then A v x*A u y*L v u x y else 0) := by
    rw [←h u v x y]
    split
    · ring
    · simp
  unfold orderedColorKernel orderedColorSame orderedColorOpp
  simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [orderedColor_swap_roots (fun u v x y => A u x*A u y*L u v x y),
      orderedColor_swap_roots (fun u v x y => A u x*A v y*L u v x y)]
  ring

noncomputable def exteriorCodegree (A : V → V → ℝ) (u v x y : V) : ℝ :=
  ∑ z, if z≠u ∧ z≠v ∧ z≠x ∧ z≠y then A x z*A y z else 0

theorem exteriorCodegree_swap_roots (A : V → V → ℝ) (u v x y : V) :
    exteriorCodegree A u v x y=exteriorCodegree A v u x y := by
  unfold exteriorCodegree
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  aesop

theorem orderedColorKernel_sub_const (A : V → V → ℝ)
    (L : V → V → V → V → ℝ) (k : ℝ) :
    orderedColorKernel A (fun u v x y => L u v x y-k)=
      orderedColorKernel A L-k*orderedColorKernel A (fun _ _ _ _ => 1) := by
  unfold orderedColorKernel
  have h (u v x y : V) :
    (if distinctCycle u v x y then (A u x-A v x)*(A u y-A v y)*(L u v x y-k) else 0) =
      (if distinctCycle u v x y then (A u x-A v x)*(A u y-A v y)*L u v x y else 0)
      - k*(if distinctCycle u v x y then (A u x-A v x)*(A u y-A v y)*1 else 0) := by
    split
    · ring
    · simp
  simp_rw [h,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem orderedColor_exterior_centered (A : V → V → ℝ) (k : ℝ) :
    orderedColorKernel A (fun u v x y => exteriorCodegree A u v x y-k)=
      2*(orderedColorSame A (exteriorCodegree A)-orderedColorOpp A (exteriorCodegree A))
       -2*k*(orderedColorSame A (fun _ _ _ _ => 1)-orderedColorOpp A (fun _ _ _ _ => 1)) := by
  rw [orderedColorKernel_sub_const,orderedColorKernel_eq A _ (exteriorCodegree_swap_roots A),
    orderedColorKernel_eq A _ (fun _ _ _ _ => rfl)]
  ring

end JSP960.BookPrivateCavity.SameM

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I]
def mass (x : I → ℝ) (T : Finset I) := ∑ j ∈ T, x j

structure Bistochastic (x : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ x i j
  row : ∀ i, ∑ j, x i j = 1
  col : ∀ j, ∑ i, x i j = 1

theorem mass_compl {x : I → ℝ} (hx : ∑ j, x j = 1) (T : Finset I) :
    mass x Tᶜ = 1 - mass x T := by
  unfold mass
  rw [← hx,← sum_add_sum_compl T x,add_sub_cancel_left]

variable {x : I → I → ℝ} (h : Bistochastic x)
include h

theorem inject {A : Finset I} {p : I → I}
    (hp : ∀ i ∈ A, 1/2 < x i (p i)) : Set.InjOn p A := by
  intro i hi j hj he
  by_contra hn
  have hub := sum_le_sum_of_subset_of_nonneg
    (subset_univ ({i,j} : Finset I)) (f := fun l => x l (p i)) (fun l _ _ => h.nn l _)
  rw [sum_pair hn,h.col] at hub
  have hj' := hp j hj
  rw [← he] at hj'
  linarith [hp i hi]

theorem across (A C : Finset I) (hc : C.card = A.card) :
    ∑ i ∈ A, mass (x i) Cᶜ = ∑ i ∈ Aᶜ, mass (x i) C := by
  have he : ∑ i, mass (x i) C = A.card := by
    unfold mass
    rw [sum_comm]
    simp [h.col,hc]
  simp_rw [mass_compl (h.row _)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [← sum_add_sum_compl A] at he
  linarith
end Response.Overlap

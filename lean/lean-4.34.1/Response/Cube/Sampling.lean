module

public import Response.Cube.Moments
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

variable {d : ℕ}

/-- Orienting an unoriented edge is equivalent to marking a coordinate at a vertex. -/
def oriented (d : ℕ) : Edge d × Bool ≃ Vertex d × Fin d where
  toFun e := (Function.update e.1.val.2 e.1.val.1 e.2, e.1.val.1)
  invFun p := (side p.1 p.2, p.1 p.2)
  left_inv := by
    rintro ⟨⟨⟨i,x⟩,h⟩,b⟩
    change x i = false at h
    apply Prod.ext
    · apply Subtype.ext
      simp [side, ← h]
    · simp
  right_inv := by rintro ⟨x,i⟩; simp [side]

theorem edges_eq (d : ℕ) : edges d * 2 = (2:ℝ)^d * d := by
  have h := Fintype.card_congr (oriented d)
  simp [Vertex] at h
  unfold edges
  exact_mod_cast h

/-- The auxiliary set produces only the number of clocks before the cutoff.
Conditional on this number, the active labels are the initial segment of
the very same permutation used for the terminal outcome. -/
def draw (π : Order d) (A : Finset (Edge d)) : Outcome d :=
  (π, ((schedule π).take A.card).toFinset)

def weight (τ : ℝ) (A : Finset (Edge d)) : ℝ :=
  τ^A.card * (1-τ)^Aᶜ.card

theorem weight_sum (d : ℕ) (τ : ℝ) : ∑ A : Finset (Edge d), weight τ A = 1 := by
  have h := Fintype.prod_add (fun _ : Edge d => τ) (fun _ => 1-τ)
  simpa [weight] using h.symm

def average (d : ℕ) (τ : ℝ) : (Outcome d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ π : Order d, ∑ A, weight τ A * f (draw π A)) / Fintype.card (Order d)
  map_add' := by
    intro f g
    simp [mul_add,sum_add_distrib,add_div]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← mul_div_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro π _
    rw [mul_sum]
    apply sum_congr rfl
    intro A _
    ring

theorem average_first (τ : ℝ) (f : Order d → ℝ) :
    average d τ (fun ω => f ω.1) = (∑ π, f π) / Fintype.card (Order d) := by
  change (∑ π, ∑ A : Finset (Edge d), weight τ A * f π) / _ = _
  simp_rw [← sum_mul,weight_sum,one_mul]

theorem average_order (τ : ℝ) (f : Order d → ℝ) :
    average d τ (fun ω => f (normalized ω)) = (∑ π, f π) / Fintype.card (Order d) := by
  change (∑ π, ∑ A : Finset (Edge d), weight τ A * f
    (normalized (π,((schedule π).take A.card).toFinset))) / _ = _
  simp_rw [normalized_take,← sum_mul,weight_sum,one_mul]

def clockSampling (d : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hu : τ ≤ 1) : Sampling d where
  E := average d τ
  mono := by
    intro f g h
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro π _
    apply sum_le_sum
    intro A _
    apply mul_le_mul_of_nonneg_left (h _)
    unfold weight
    have hn := sub_nonneg.mpr hu
    positivity
  unit := by
    have h : (0:ℝ) < Fintype.card (Order d) := by positivity
    simpa [h.ne'] using average_first τ (fun _ : Order d => 1)
  marginal := by
    intro P
    simpa [prob] using average_order τ (fun π : Order d => if P π then 1 else 0)

end Response.Cube

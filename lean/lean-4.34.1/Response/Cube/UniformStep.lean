module

public import Response.Cube.Legal
public import Response.Cube.StarRun
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube.Sequential

/-- The law given by always drawing uniformly from the current legal
missing edges. At most the total edge count many additions are possible. -/
def probability (d : ℕ) (A : Finset (Edge d) → Prop) :=
  expected (fun s => if A s then 1 else 0) (Fintype.card (Edge d)) ∅

theorem uniform_order (d : ℕ) (A : Finset (Edge d) → Prop) :
    probability d A = prob d (fun π => A (terminal π)) := by
  let f := fun s => if A s then (1:ℝ) else 0
  have eq := average (s:=∅) (K:=univ) f (subset_univ _) (by simp)
    (Fintype.card (Edge d)) (by simp)
  rw [← lists_card,all_orders,sum_image schedule_inj.injOn,card_image_of_injective _ schedule_inj,
    card_univ] at eq
  have counts : (∑ π : Order d, f ((schedule π).foldl step ∅)) =
      ((univ.filter fun π => A (terminal π)).card:ℝ) := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [counts] at eq
  unfold prob
  apply (eq_div_iff (by positivity : (Fintype.card (Order d):ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact eq.symm

def JohnsonPintoSteps : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧
    Tendsto (fun d => probability d fun s =>
      c * scale d ≤ s.card ∧ (s.card:ℝ) ≤ C * scale d) atTop (nhds 1)

theorem johnson_pinto_steps : JohnsonPintoSteps := by
  obtain ⟨c,C,lo,hi,h⟩ := johnson_pinto
  refine ⟨c,C,lo,hi,?_⟩
  simp_rw [uniform_order]
  exact h

end Response.Cube.Sequential

module

public import Response.Zigzag.Splice
public import Response.Zigzag.Swap
public import Response.Zigzag.Median
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n : ℕ}

theorem row_abs {G H : Graph n} (v : Fin n)
    (h : ∀ e : Fin n × Fin n, e.1 ≠ v → (e ∈ G.val ↔ e ∈ H.val)) :
    |(chi G:ℝ) - chi H| ≤ 1 := by
  have h1 : (chi H:ℝ) ≤ chi G + 1 := by
    exact_mod_cast one_row v (G := G) (H := H) fun e he => (h e he).mpr
  have h2 : (chi G:ℝ) ≤ chi H + 1 := by
    exact_mod_cast one_row v (G := H) (H := G) fun e he => (h e he).mp
  rw [abs_le]; constructor <;> linarith

theorem cost (n : ℕ) : ∃ c : ℝ, ∑ G : Graph n, ((chi G:ℝ)-c)^2 ≤
    n * (Fintype.card (Graph n):ℝ) := by
  apply centre_cost (fun G : Graph n => (chi G:ℝ))
  apply path_variance (fun G : Graph n => (chi G:ℝ)) n (fun j x => chi (hybrid j x))
  · intro x; rw [prefix_zero]
  · intro x; rw [prefix_all]
  intro j hj
  refine ⟨exchange j,fun x => ?_⟩
  change ((chi (hybrid j (turn j x)):ℝ) - chi (hybrid (j+1) (turn j x)) = _) ∧
    |(chi x.1:ℝ)-chi (turn j x).1| ≤ 1 ∧ _
  rw [(prefixes j x).1,(prefixes j x).2]
  refine ⟨(neg_sub _ _).symm,?_,?_⟩
  · apply row_abs ⟨j,hj⟩
    intro e he
    have hn : e.1.val ≠ j := fun eq => he (Fin.ext eq)
    simp [turn,mem_splice,hn]
  apply row_abs ⟨j,hj⟩
  intro e he
  have hn : e.1.val ≠ j := fun eq => he (Fin.ext eq)
  have hi : e.1.val < j + 1 ↔ e.1.val < j := by omega
  simp only [hybrid,mem_splice,hi]
  split_ifs <;> rfl
end Response.Zigzag

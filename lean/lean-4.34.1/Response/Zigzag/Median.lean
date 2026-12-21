module

public import Response.Zigzag.Model
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag
variable {n : ℕ}

theorem prob_nonneg (p : ℝ → Prop) : 0 ≤ prob n p := by unfold prob; positivity
theorem prob_le (p : ℝ → Prop) : prob n p ≤ 1 := by
  exact (mono (q := fun _ => True) (fun _ _ => trivial)).trans_eq (prob_one _ fun _ => trivial)

theorem has_median (n : ℕ) : ∃ m : ℝ, median n m := by
  have h : ∃ k : ℕ, 1/2 ≤ prob n (· ≤ (k:ℝ)) := by
    refine ⟨n,?_⟩
    rw [prob_one _ (fun G => by exact_mod_cast chi_bound G)]
    norm_num
  let m := Nat.find h
  refine ⟨m,Nat.find_spec h,?_⟩
  by_cases hz : m = 0
  · rw [hz,prob_one _ (fun G => by simp)]
    norm_num
  have he : prob n (fun x => ¬ (m:ℝ) ≤ x) = prob n (· ≤ ((m-1:ℕ):ℝ)) := by
    unfold prob
    congr 3
    ext G
    simp only [mem_filter,mem_univ,true_and,not_le,Nat.cast_le]
    omega
  have hl : ¬1/2 ≤ prob n (· ≤ ((m-1:ℕ):ℝ)) := Nat.find_min h (show m - 1 < m by omega)
  linarith [complement n ((m:ℝ) ≤ ·)]

def middle (n : ℕ) := Classical.choose (has_median n)

theorem centre {c m r : ℝ} (hm : median n m)
    (hp : 1/2 < prob n (fun x => |x-c| ≤ r)) : |m-c| ≤ r := by
  rw [abs_le]
  constructor
  · by_contra! hh
    have h' := mono (n := n) (p := fun x => |x-c| ≤ r) (q := fun x => ¬ x ≤ m)
      (fun x hx => by linarith [(abs_le.mp hx).1])
    linarith [hm.1,complement n (· ≤ m)]
  by_contra! hh
  have h' := mono (n := n) (p := fun x => |x-c| ≤ r) (q := fun x => ¬ m ≤ x)
    (fun x hx => by linarith [(abs_le.mp hx).2])
  linarith [hm.2,complement n (m ≤ ·)]

theorem shift {c m r : ℝ} (hm : median n m)
    (hp : 1/2 < prob n (fun x => |x-c| ≤ r)) :
    prob n (fun x => |x-c| ≤ r) ≤ prob n (fun x => |x-m| ≤ 2*r) := by
  apply mono
  intro x hx
  have h := centre hm hp
  rw [abs_le] at hx h ⊢
  constructor <;> linarith
end Response.Zigzag

module

public import Response.Cube.Cell
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

structure Experiment (X : Space) where
  success : Set X.Ω
  excessive : Set X.Ω
  sm : MeasurableSet success
  em : MeasurableSet excessive

namespace Experiment
variable {X : Space} {d : ℕ} (E : Experiment X)
    {S : Sampling d} {G : Objective d} {T : Region d} {c p : ℝ}
    {D L R : Cell X}

/-- The local obligations are set relations on the ideal clock
sample, plus the actual transcript semantics on the cube. -/
def sim (S : Sampling d) (G : Objective d) (D : Cell X) (T : Region d) (c : ℝ) :=
  ∃ z ≤ D.chance E.excessive, Program S G T c (D.chance E.success) z

theorem answer (b : Bool) (ok : sound G T (fun _ => b = true)) (paid : G.paid c)
    (yes : b = true → D.set ⊆ E.success)
    (no : b = false → Disjoint D.set E.success) :
    E.sim S G D T c := by
  refine ⟨0,D.nonneg _,?_⟩
  have h : D.chance E.success = if b then 1 else 0 := by
    cases b
    · exact D.none (no rfl)
    · exact D.full (yes rfl)
  rw [h]
  exact .answer b ok paid

theorem cap (U : Region d) (ok : sound G T U) (paid : G.paid c)
    (over : D.set ⊆ E.excessive) : E.sim S G D T c :=
  ⟨1,(D.full over).symm.le,.stop U _ (D.nonneg _) (D.upper _) ok paid⟩

theorem test (W : Finset (Edge d)) (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : D.Fork L R p)
    (pos : E.sim S G L (fun ω => T ω ∧ query W ω)
      (c + |probability S T (query W) p-p|))
    (neg : E.sim S G R (fun ω => T ω ∧ ¬query W ω)
      (c + |probability S T (query W) p-p|)) :
    E.sim S G D T c := by
  obtain ⟨u,hu',a⟩ := pos
  obtain ⟨v,hv,b⟩ := neg
  refine ⟨blend p u v,?_,?_⟩
  · rw [h.average E.em]
    exact add_le_add (mul_le_mul_of_nonneg_left hu' hp)
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu))
  · rw [h.average E.sm]
    exact .test W p hp hu a b

theorem discard (W : Finset (Edge d)) (U : Region d) (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : D.Fork L R p)
    (ok : sound G (fun ω => T ω ∧ query W ω) U)
    (neg : E.sim S G R (fun ω => T ω ∧ ¬query W ω)
      (c + (probability S T (query W) p+p))) :
    E.sim S G D T c := by
  obtain ⟨v,hv,b⟩ := neg
  refine ⟨(1-p)*v,?_,?_⟩
  · rw [h.average E.em]
    exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu)).trans
      (le_add_of_nonneg_left (mul_nonneg hp (L.nonneg _)))
  · rw [h.average E.sm]
    exact .discard W U p _ hp hu (L.nonneg _) (L.upper _) ok b

theorem reveal (J : Finset (Edge d)) (C : Finset (Finset (Edge d))) (M : Finset (Ranking J))
    {f : Ranking J → Cell X} (split : D.Split M f)
    (continuation : ∀ σ ∈ M, E.sim S G (f σ) (transcript J σ C) c) :
    E.sim S G D (rankCell J C M) c := by
  have ex : ∀ σ, ∃ z, σ ∈ M → z ≤ (f σ).chance E.excessive ∧
      Program S G (transcript J σ C) c ((f σ).chance E.success) z := by
    intro σ
    by_cases h : σ ∈ M
    · obtain ⟨z,hz,b⟩ := continuation σ h
      exact ⟨z,fun _ => ⟨hz,b⟩⟩
    · exact ⟨0,fun hh => False.elim (h hh)⟩
  choose z h using ex
  refine ⟨(∑ σ ∈ M, z σ)/M.card,?_,?_⟩
  · rw [split.average E.em]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ he => (h σ he).1)
      (by positivity)
  · rw [split.average E.sm]
    exact .reveal J C M split.ne (fun σ => (f σ).chance E.success) z
      (fun σ he => (h σ he).2)

end Experiment
end Response.Cube.Ideal

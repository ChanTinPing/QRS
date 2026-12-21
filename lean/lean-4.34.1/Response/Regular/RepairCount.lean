module

public import Response.Regular.RepairTriple
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

include D in
theorem finite_count (app : Applicable src R) {d K : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d)
    {μ B : ℝ} (pos : 0 < μ) (N : 0 < Fintype.card V) (b : 0 < B) (k : 0 < K)
    (many : 2 ≤ (U.card:ℝ))
    (large : μ*Fintype.card V + 4*(d:ℝ)*K ≤ (U.card:ℝ)/2)
    (h1 : (∑ ω ∈ t, ((cyclic src R U (r ω)).card:ℝ)) ≤ (K:ℝ)/8 * (t.card:ℝ))
    (h2 : (∑ ω ∈ t, mass src R U (r ω)) ≤ B*Fintype.card V/8 * t.card)
    (h3 : target U (penalty src R U) ≤ U.card / (100:ℝ)) :
    (t.card:ℝ) ≤ 2*factor d μ K B * (forests src R U t r).card := by
  let f := penalty src R U
  have small : (∑ ω ∈ t, score U f (r ω)) ≤ (U.card:ℝ)/4/8 * t.card := by
    rw [D.first (by exact_mod_cast (show 1 < (U.card:ℝ) by linarith)) f
      (fun _ _ => Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (h3.trans (by linarith)) (Nat.cast_nonneg _)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite D src R app deg pos N K b.le) (by norm_num))
  refine triple (by positivity) (by positivity) (by linarith) ?_ h1 h2 small ?_
  · intro ω _
    exact ⟨Nat.cast_nonneg _,sum_nonneg fun _ _ => Nat.cast_nonneg _,
      sum_nonneg fun _ _ => Nat.cast_nonneg _⟩
  intro ω hω x y z
  have s := supply src R (D.turn ω hω) (D.stays ω hω) app.2
  exact mem_filter.mpr ⟨hω,by exact_mod_cast x,y,large.trans (by unfold f at z; linarith only [s,z])⟩

end Response.Regular.Repair

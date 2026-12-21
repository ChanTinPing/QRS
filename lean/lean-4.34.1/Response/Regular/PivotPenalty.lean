module

public import Response.Regular.PivotRelative
@[expose] public section

open Real Finset Filter Topology
noncomputable section
namespace Response.Regular.Pivot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n N : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem scalar_penalty {D F U V c ρ d b : ℝ} (hd : 0 ≤ d) (hp : 0 < ρ) (ht : ρ < 1)
    (pos : 0 ≤ U) (bb : 0 ≤ b) (hc : 2*ρ ≤ c)
    (lo : U/(1+ρ) ≤ D) (hi : F ≤ V/(1-ρ))
    (loss : -U + d*V ≤ -c*(U+b)) :
    -D + d*F ≤ -c*b := by
  have t := (le_div_iff₀ (sub_pos.mpr ht)).mp hi
  have a : (1-2*ρ)*U ≤ (1-ρ)*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ht.le))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg ρ) pos]
  have e := mul_le_mul_of_nonneg_left t hd
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [a,e,loss,mul_le_mul_of_nonneg_right hc pos,
    mul_nonneg (mul_nonneg hp.le ((by positivity : 0 ≤ 2*ρ).trans hc)) bb]

include g in
theorem penalty (t : X → ℕ) (size : ∑ x, t x = N) (hn : 0 < N)
    (sym : ∀ a, joinedCounts f t a = joinedCounts f t a.swap)
    {c ρ b : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (hc : 2*ρ ≤ c) (bb : 0 ≤ b)
    (lo : ∀ x, (1-ρ)*p x ≤ freq N t x) (hi : ∀ x, freq N t x ≤ (1+ρ)*p x)
    (loss : form f p H (fluct N (freq N t) p) ≤ -c*(quad p (fluct N (freq N t) p) + b)) :
    action N t - action (N*(n+1)) (joinedCounts f t) / 2 -
      N * (z-((n+1:ℕ):ℝ)/2*q) ≤ -c*b := by
  have a := (sandwich hp.le ht N _ p (fun x => (g.pos x).le) lo hi).1
  have l := relative_ports g t lo hi
  have bnd := (sandwich hp.le ht N (exposure f N t) (Function.uncurry H)
    (fun a => table_pos g.law (by positivity) (fun x => (g.pos x).le) _ _)
    (fun i => (l i).1) (fun i => (l i).2)).2
  rw [← fluctuation g] at bnd
  rw [exact_shift g t size hn sym]
  refine scalar_penalty (by positivity) hp ht ?_ bb hc a bnd loss
  exact sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (g.pos _).le)

end Response.Regular.Pivot

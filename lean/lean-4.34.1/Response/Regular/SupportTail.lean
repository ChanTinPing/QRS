module

public import Response.Regular.SupportRate
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {d : ℕ}

omit [DecidableEq V] in
theorem support_light {N A w δ : ℝ} (ha : 0 < A) (hn : 0 < N)
    (hk : 1 ≤ (Fintype.card C:ℝ)) (hv : 6 * δ * A ≤ 1/2)
    (edge : 2 * w * d^2 * N ≤ A * Fintype.card C * log (Fintype.card C))
    {a : V → C} (small : ∀ i, Fintype.card C * ((colourSize a i:ℝ)/N) ≤ 6 * δ) :
    a ∈ lightCentres V C d w (log (Fintype.card C) / 2) := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  let k := (Fintype.card C:ℝ)
  have le := log_nonneg hk
  calc
    _ = (2*w*d^2*N)*((colourSize a i:ℝ)/N) := by field_simp
    _ ≤ (A*k*log k)*((colourSize a i:ℝ)/N) :=
      mul_le_mul_of_nonneg_right edge (by positivity)
    _ = (k*((colourSize a i:ℝ)/N))*A*log k := by ring
    _ ≤ 1/2*log k := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (small i) ha.le).trans hv) le
    _ = _ := by unfold k; ring

omit [Fintype V] in
theorem support_tail (u : Finset V) (C : Type) [Fintype C] [DecidableEq C]
    (r d : ℕ) {A B w : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hw : 0 < w)
    (hk : 0 < (Fintype.card C:ℝ)) (site : B*(Fintype.card C:ℝ)^3 ≤ A)
    (edge : 2*w*d^2*u.card ≤ A*Fintype.card C*log (Fintype.card C))
    (large : 32*exp 2*A^2 ≤ log (Fintype.card C)) :
    (∑ s ∈ range (u.card+1), ∑ U ∈ u.powersetCard (r+s),
      supportWeight (↥U) C d B w (log (Fintype.card C)/2)) ≤
      (1/2:ℝ)^r * 2 := by
  have geo (n : ℕ) : ∑ s ∈ range n, (1/2:ℝ)^s ≤ 2 := by
    have eq : ∑ s ∈ range n, (1/2:ℝ)^s = 2 - 2*(1/2:ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
    rw [eq]
    exact sub_le_self _ (by positivity)
  have rate := support_rate ha hk (Nat.cast_nonneg u.card) hw site edge large
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo (u.card+1)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← pow_add]
  exact (support_total u C (r+s) d hb hw).trans (pow_le_pow_left₀ (by positivity) rate _)

end Response.Regular

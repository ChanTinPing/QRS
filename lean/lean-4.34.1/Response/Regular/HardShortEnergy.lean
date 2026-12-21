module

public import Response.Regular.BothMoments
public import Response.Regular.ShortHardSum
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {V : Labels C → ℝ} {k U : ℝ}

theorem hard_short_energy {p : ℝ} (hp : 0 < p) (hl : p ≤ 1/2)
    (small : Fintype.card C*p < 1) (hq : q p (Fintype.card C) ≠ 0)
    (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (hard : hardPair a = true) (norm : ∑ b, letterBase p a b*T a b = 1)
    (hk : 1 ≤ k) (un : 0 ≤ U) (nv : ∀ i, 0 ≤ V i)
    (s : ∀ i, squareProfile (rowShift p T i) (150000*U*(V i)^2) (150000*(V i)^2))
    (z : ℝ) {M ρ b h : ℝ} (hm : 1 ≤ M) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (q : ℕ)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ 1/k*ρ) :
    let W := maskSize (reciprocalRoot k) V a
    let L := 10000*(1+(q:ℝ))*normFactor C q k U
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      if I.card+J.card ≤ q then refinedCost p d T a z M I J else 0) ≤
      exp 2*((d+1:ℕ):ℝ)^2 * (2*ρ*(L*V a*W) + ρ^2*(L*W^2)) := by
  intro W L
  have kp : 0 < k := by linarith
  have ny : 0 ≤ 1/k := by positivity
  let P := directPrice (rowShift p T a)
  let Q := fun I J => 2*P I J + changedPrice p T a I J
  have nn := price_nonneg p T a
  have zero := shift_total (by linarith) hq T a norm
  have r := short_hard_sum p d T a hard zero z hm ny lo hi hn q good rate P Q
    (fun i j => (nn i j).1) (fun i j =>
      add_nonneg (mul_nonneg (by norm_num) (nn i j).1) (nn i j).2)
    (fun _ i _ j => priced_gradients hp hl small hq T a norm hm i j)
  obtain ⟨l,m⟩ := both_moments hk un q nv p T s a
  have c := short_cross ny l m
  have wn : 0 ≤ W := add_nonneg (add_nonneg (add_nonneg (nv _) (nv _)) (nv _))
    (mul_nonneg (root_scale hk).1.le (nv _))
  have ln : 0 ≤ L := mul_nonneg (by positivity) (normFactor_pos C q kp un)
  have t : √(L*(V a)^2*(L*W^2)) = L*V a*W := by
    rw [show L*(V a)^2*(L*W^2) = (L*V a*W)^2 by ring]
    exact sqrt_sq (mul_nonneg (mul_nonneg ln (nv _)) wn)
  exact r.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (c.trans_eq t) (by positivity))
    (mul_le_mul_of_nonneg_left m (sq_nonneg _))) (by positivity))

end Response.Regular

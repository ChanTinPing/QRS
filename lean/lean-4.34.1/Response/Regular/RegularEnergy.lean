module

public import Response.Regular.ProfileVariation
public import Response.Regular.SelectedBounds
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def regularPrice (k d V W M ρ b u N : ℝ) (q n s : ℕ) :=
  exp 2*d^2 * ρ^s *
    ((8+2*(q:ℝ))*N*V^2 + ρ^2*(2*(2^2*((8+2*(q:ℝ))*N*V^2) + (32+4608*(q:ℝ))*N*W^2))) +
    exp 2*(d^2*(153600000*k^3*W^2)) * (2 * exp (k*(u*(1+2*M*exp 1)^2*exp (-d*b)))) / u^n

theorem regular_energy {p t : ℝ} (H : Labels C → Labels C → ℝ) (r : ShiftBounds H p t)
    (d : ℕ) (a : Labels C) {z M ρ b h u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hm : 1 ≤ M) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (hn : 0 ≤ h) (hu : 1 ≤ u)
    (q₀ n : ℕ) (cut : q₀+1 = 2*n) :
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let V := basicSize (squarePrice p H) (rowError H J)
    let W := maskSize (reciprocalRoot k) V
    let U := 160*softCut k/t
    let N := normFactor C q₀ k U
    let m := ((d+1:ℕ):ℝ)
    RegularInput a (bareInput p T a z) b h →
    2*M*exp 1 * exp (-m*(b-(q₀:ℝ)/4*h)) ≤ 1/(k:ℝ)*ρ →
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, refinedCost p d T a z M I J) ≤
      regularPrice k m (V a) (W a) M ρ b u N q₀ n (pairDegree a) := by
  intro k J T V W U N m good rate
  obtain ⟨hk,hp,hl,small,hq,un,nt,norm,s⟩ := r
  have k1 : 1 ≤ (k:ℝ) := by unfold k; linarith
  have kp : 0 < (k:ℝ) := by linarith
  have up : 0 ≤ U := le_trans (by positivity : 0 ≤ 64/(k:ℝ)) un
  have nv (i) : 0 ≤ V i := sqrt_nonneg _
  have e := regular_sum hp hl small (show q p k ≠ 0 by unfold k; linarith) d T nt a (norm a)
    hz hm (by positivity : 0 ≤ 1/(k:ℝ)) lo hi hn hu q₀ n cut good rate
  have v := base_moments k1 up q₀ (s a)
  have w := mask_moments k1 up q₀ nv (rowShift p T) s a
  have tv := profile_variation k1 rfl nv p T s a
  refine e.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add v (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2^2)) w)
        (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
  · have pu : 0 < u := by linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left tv (sq_nonneg _)

end Response.Regular

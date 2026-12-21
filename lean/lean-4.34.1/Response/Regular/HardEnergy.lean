module

public import Response.Regular.HardShortEnergy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def hardPrice (k d V W M ρ b u N : ℝ) (q n : ℕ) :=
  let L := 10000*(1+(q:ℝ))*N
  exp 2*d^2 * (2*ρ*(L*V*W) + ρ^2*(L*W^2)) +
    exp 2*(d^2*(153600000*k^3*W^2)) * (2 * exp (k*(u*(1+2*M*exp 1)^2*exp (-d*b)))) / u^n

theorem hard_energy {p t : ℝ} (H : Labels C → Labels C → ℝ) (r : ShiftBounds H p t)
    (d : ℕ) (a : Labels C) (hard : hardPair a = true) {z M ρ b h u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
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
      hardPrice k m (V a) (W a) M ρ b u N q₀ n := by
  intro k J T V W U N m good rate
  obtain ⟨hk,hp,hl,small,hq,un,nt,norm,s⟩ := r
  have k1 : 1 ≤ (k:ℝ) := by unfold k; linarith
  have kp : 0 < (k:ℝ) := by linarith
  have up : 0 ≤ U := le_trans (by positivity : 0 ≤ 64/(k:ℝ)) un
  have nv (i) : 0 ≤ V i := sqrt_nonneg _
  have qpos : q p k ≠ 0 := by unfold k; linarith
  have short := hard_short_energy hp hl small qpos d T a hard (norm a)
    k1 up nv s z hm lo hi hn q₀ good rate
  have e := set_tail hp hl small qpos hz.1 hz.2 T nt a (norm a) hm hu d n
    good.2.2.1 good.2.2.2.1
  have pu : 0 < u := by linarith
  have tail := (le_div_iff₀ (pow_pos pu n)).mpr ((mul_comm _ _).trans_le e)
  have tv := profile_variation k1 rfl nv p T s a
  refine le_trans ?_ (add_le_add short (tail.trans ?_))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J _ => ?_
    by_cases g : I.card+J.card ≤ q₀
    · rw [ite_eq_left g,ite_eq_right (show ¬ 2*n ≤ I.card+J.card by omega),add_zero]
    · rw [ite_eq_right g,ite_eq_left (show 2*n ≤ I.card+J.card by omega),zero_add]
      exact refined_le p T a z M I J
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left tv (sq_nonneg _)

end Response.Regular

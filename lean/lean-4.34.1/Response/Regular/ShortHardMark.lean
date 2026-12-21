module

public import Response.Regular.GradedHard
public import Response.Regular.ShortMark
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem short_hard_mark (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (hard : hardPair a = true) (zero : ∑ b, rowShift p T a b = 0)
    (z : ℝ) {M ρ y b h : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (q : ℕ)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ y*ρ)
    {I J : Finset (Option C)} (si : I ∈ starSets a.1) (sj : J ∈ starSets a.2)
    (few : I.card+J.card ≤ q) :
    refinedCost p d T a z M I J ≤ exp 2*((d+1:ℕ):ℝ)^2 *
      (y^(I.card+J.card) * (2*ρ*(bareGradient p T a I J*pinGradient p T a M I J) + ρ^2*(pinGradient p T a M I J)^2)) := by
  obtain ⟨np,unit,l,r,c⟩ := good
  have e := (star_set_bounds _ si).1
  have g := (star_set_bounds _ sj).1
  have cap (i) (u : i ∈ I) (j) (v : j ∈ J) :
      (∑ x : Labels C, if x.1 = i ∧ x.2 = j then bareInput p T a z x else 0) ≤ h := by
    rw [Fintype.sum_prod_type]
    have eq (k : Option C) : (∑ l : Option C, if k = i ∧ l = j then
        bareInput p T a z (k,l) else 0) = if k = i then bareInput p T a z (i,j) else 0 := by
      by_cases t : k = i <;> simp [t]
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact c i (e u) j (g v)
  have m := small_avoid Prod.fst Prod.snd _ unit I J hn (Nat.cast_nonneg (d+1))
    (fun i u => l i (e u)) (fun j v => r j (g v)) cap
    (show ((I.card+J.card:ℕ):ℝ) ≤ 4*((q:ℝ)/4) by
      linarith only [Nat.cast_le (α:=ℝ) |>.mpr few])
  have u : 0 ≤ M := by linarith
  refine graded_hard p d T a hard zero z hm hy lo hi I J ?_
  rw [bare_avoid T a np I J]
  refine (mul_le_mul_of_nonneg_left m (pow_nonneg (by positivity : 0 ≤ 2*M*exp 1) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) rate _

end Response.Regular

module

public import ZigzagMarkBoundedDifferences
public import ZigzagTiltedMarkLaw
@[expose] public section

/-! The expectation shift under local exponential tilts, charged only
to the coordinate differences of the functional. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private theorem markTilt_mean_variation (μ L f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1)
    {B D : ℝ} (bound : ∀ a, |L a| ≤ B) (variation : ∀ a b, |f a-f b| ≤ D) :
    |markMean (markTilt μ L) f-markMean μ f| ≤ D*(exp (2*B)-1) := by
  let a₀ : Ω := Classical.choice inferInstance
  let g (a : Ω) := f a-f a₀
  have shift (ξ : Ω → ℝ) (norm : ∑ a, ξ a = 1) : markMean ξ g = markMean ξ f-f a₀ := by
    unfold markMean g
    simp only [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul]
  have h := markTilt_mean_change μ L g nn total bound (fun a => variation a a₀)
  rw [shift μ total,shift (markTilt μ L) (markTilt_total μ L nn total),sub_sub_sub_cancel_right] at h
  exact h

set_option maxHeartbeats 650000 in
theorem markProduct_tilt_variation {n : ℕ} (μ L : Fin n → Ω → ℝ) (f : (Fin n → Ω) → ℝ)
    (nn : ∀ v a, 0 ≤ μ v a) (total : ∀ v, ∑ a, μ v a = 1) (D : Fin n → ℝ)
    (variation : ∀ i (a b : Fin n → Ω), (∀ j, j ≠ i → a j = b j) → |f a-f b| ≤ D i)
    {B : ℝ} (bound : ∀ v a, |L v a| ≤ B) :
    |markMean (markProductMass (fun v => markTilt (μ v) (L v))) f-markMean (markProductMass μ) f| ≤
      (∑ v, D v)*(exp (2*B)-1) := by
  induction n with
  | zero =>
    let _ : Unique (Fin 0 → Ω) := ⟨⟨fun a => Fin.elim0 a⟩,fun p => funext fun a => Fin.elim0 a⟩
    simp [markMean,markProductMass]
  | succ n ih =>
    let ν (v : Fin n) := μ v.succ
    let L' (v : Fin n) := L v.succ
    let ν' (v : Fin n) := markTilt (ν v) (L' v)
    let h (tail : Fin n → Ω) (a : Ω) := f (Fin.cons a tail)
    let f' (tail : Fin n → Ω) := markMean (μ 0) (h tail)
    let g' (tail : Fin n → Ω) := markMean (markTilt (μ 0) (L 0)) (h tail)
    let c := exp (2*B)-1
    have v₀ (tail : Fin n → Ω) (a b : Ω) : |h tail a-h tail b| ≤ D 0 := by
      apply variation 0
      intro j hj
      exact Fin.cases (fun contra => (contra rfl).elim) (fun _ _ => rfl) j hj
    have v₁ (i : Fin n) (p q : Fin n → Ω) (same : ∀ j, j ≠ i → p j = q j) : |f' p-f' q| ≤ D i.succ := by
      unfold f' markMean
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun a => μ 0 a*D i.succ) fun a _ => ?_).trans_eq ?_)
      · rw [← mul_sub,abs_mul,abs_of_nonneg (nn 0 a)]
        refine mul_le_mul_of_nonneg_left (variation i.succ (Fin.cons a p) (Fin.cons a q) ?_) (nn 0 a)
        intro j hne
        refine Fin.cases (fun _ => rfl) (fun j ne => ?_) j hne
        simpa only [Fin.cons_succ] using same j (fun eq => ne (congrArg Fin.succ eq))
      · rw [← sum_mul,total,one_mul]
    have step : |markMean (markProductMass ν') g'-markMean (markProductMass ν') f'| ≤ D 0*c := by
      unfold markMean
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun a => markProductMass ν' a*(D 0*c))
        (fun a _ => ?_)).trans_eq ?_)
      · have pn : 0 ≤ markProductMass ν' a := prod_nonneg fun v _ =>
          markTilt_nonneg (ν v) (L' v) (nn v.succ) (total v.succ) (a v)
        rw [← mul_sub,abs_mul,abs_of_nonneg pn]
        exact mul_le_mul_of_nonneg_left (markTilt_mean_variation (μ 0) (L 0) (h a) (nn 0) (total 0)
          (bound 0) (v₀ a)) pn
      · have t : (∑ a : Fin n → Ω, markProductMass ν' a) = 1 := by
          convert markProductMass_total ν' (fun v => markTilt_total (ν v) (L' v) (nn v.succ) (total v.succ)) using 1
          exact sum_congr (by ext a; simp only [mem_univ]) (fun _ _ => rfl)
        rw [← sum_mul,t,one_mul]
    have tail := ih ν L' f' (fun v => nn v.succ) (fun v => total v.succ) (fun v => D v.succ) v₁
      (fun v => bound v.succ)
    rw [markMean_cons,markMean_cons,Fin.sum_univ_succ]
    refine (abs_sub_le _ (markMean (markProductMass ν') f') _).trans ((add_le_add step tail).trans_eq ?_)
    ring

end Response.Zigzag.Replica.FibreRepair

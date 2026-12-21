module

public import ZigzagMarkSubgaussian
public import Mathlib.Data.Fin.Tuple.Finset
@[expose] public section

/-! Finite-product concentration for a functional with coordinate
differences bounded uniformly over the remaining coordinates. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω]

theorem markMean_cons {n : ℕ} (μ : Fin (n+1) → Ω → ℝ) (f : (Fin (n+1) → Ω) → ℝ) :
    markMean (markProductMass μ) f =
      markMean (markProductMass (fun j : Fin n => μ j.succ))
        (fun bits => markMean (μ 0) (fun a => f (Fin.cons a bits))) := by
  unfold markMean markProductMass
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  have h := Fintype.sum_equiv e (fun key => (∏ v, μ v (e key v))*f (e key))
    (fun bits => (∏ v, μ v (bits v))*f bits) (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun bits _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change (∏ v, μ v (Fin.cons (α:=fun _ : Fin (n+1) => Ω) a bits v))*f (Fin.cons a bits) = _
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

private theorem markMean_sub_center (μ f : Ω → ℝ) (total : ∑ a, μ a = 1) :
    markMean μ (fun a => f a-markMean μ f) = 0 := by
  conv_lhs => unfold markMean; simp only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]
  exact sub_self _

private theorem markMean_center_bound (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1)
    {D : ℝ} (variation : ∀ a z, |f a-f z| ≤ D) (a : Ω) :
    |f a-markMean μ f| ≤ D := by
  unfold markMean
  have aeq : f a = ∑ z, μ z*f a := by rw [← sum_mul,total,one_mul]
  conv_lhs => rw [aeq]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun z => μ z*D) (fun z _ => ?_)).trans_eq ?_)
  · rw [← mul_sub,abs_mul,abs_of_nonneg (nn z)]
    exact mul_le_mul_of_nonneg_left (variation a z) (nn z)
  · rw [← sum_mul,total,one_mul]

set_option maxHeartbeats 650000 in
theorem markMean_bounded_differences {n : ℕ} (μ : Fin n → Ω → ℝ) (f : (Fin n → Ω) → ℝ)
    (nn : ∀ v a, 0 ≤ μ v a) (total : ∀ v, ∑ a, μ v a = 1) (D : Fin n → ℝ) (Dn : ∀ v, 0 ≤ D v)
    (variation : ∀ i (a b : Fin n → Ω), (∀ j, j ≠ i → a j = b j) → |f a-f b| ≤ D i) (t : ℝ) :
    markMean (markProductMass μ) (fun a => exp (t*(f a-markMean (markProductMass μ) f))) ≤
      exp ((∑ v, (D v)^2)*t^2/2) := by
  induction n with
  | zero =>
    let _ : Unique (Fin 0 → Ω) := ⟨⟨fun a => Fin.elim0 a⟩,fun p => funext fun a => Fin.elim0 a⟩
    simp [markMean,markProductMass]
  | succ n ih =>
    let ν (v : Fin n) := μ v.succ
    let h (tail : Fin n → Ω) (a : Ω) := f (Fin.cons a tail)
    let f' (tail : Fin n → Ω) := markMean (μ 0) (h tail)
    let M := markMean (markProductMass μ) f
    have Me : M = markMean (markProductMass ν) f' := markMean_cons μ f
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
    have step (tail : Fin n → Ω) :
        markMean (μ 0) (fun a => exp (t*(h tail a-M))) ≤
          exp (t*(f' tail-M))*exp ((D 0)^2*t^2/2) := by
      have e (a : Ω) : exp (t*(h tail a-M)) =
          exp (t*(f' tail-M))*exp (t*(h tail a-f' tail)) := by
        rw [← exp_add]
        congr 1
        ring
      unfold markMean
      simp_rw [e]
      have eq (a : Ω) : μ 0 a*(exp (t*(f' tail-M))*exp (t*(h tail a-f' tail))) =
          exp (t*(f' tail-M))*(μ 0 a*exp (t*(h tail a-f' tail))) := by ring
      rw [sum_congr rfl (fun a _ => eq a),← mul_sum]
      exact mul_le_mul_of_nonneg_left (markMean_exp_le (μ 0) (fun a => h tail a-f' tail) (nn 0) (total 0)
        (markMean_sub_center (μ 0) (h tail) (total 0)) (Dn 0)
        (markMean_center_bound (μ 0) (h tail) (nn 0) (total 0) (v₀ tail)) t) (exp_pos _).le
    rw [markMean_cons]
    change (∑ a, markProductMass ν a*markMean (μ 0) (fun v => exp (t*(h a v-M)))) ≤ _
    refine (sum_le_sum (g:=fun a => markProductMass ν a*(exp (t*(f' a-M))*exp ((D 0)^2*t^2/2))) fun a _ =>
      mul_le_mul_of_nonneg_left (step a) (prod_nonneg fun v _ => nn v.succ (a v))).trans ?_
    simp_rw [← mul_assoc,← sum_mul]
    change markMean (markProductMass ν) (fun a => exp (t*(f' a-M)))*exp ((D 0)^2*t^2/2) ≤ _
    rw [Me]
    refine (mul_le_mul_of_nonneg_right (ih ν f' (fun v => nn v.succ) (fun v => total v.succ) (fun v => D v.succ)
      (fun v => Dn v.succ) v₁) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,Fin.sum_univ_succ]
    congr 1
    ring

end Response.Zigzag.Replica.FibreRepair

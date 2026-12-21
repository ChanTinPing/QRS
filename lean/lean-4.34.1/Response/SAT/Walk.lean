module

public import Response.SAT.Poly
public import Response.SAT.Inverse
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Disk
open ER (Law UnitInterval)
variable {ρ σ : Law} {f : Hit → ℂ} {e : ℝ}

def Live (ρ : Law) := ∀ᵐ x ∂ρ.toMeasure, 0 < x.val

def Dist (ρ σ : Law) (f : Hit → ℂ) (e : ℝ) :=
  ∀ a : Hit, 0 < a.val →
    ‖(∫ x, f (mult a x) ∂ρ.toMeasure) - ∫ x, f (mult a x) ∂σ.toMeasure‖ ≤ e

theorem Dist.start (h : Dist ρ σ f e) :
    ‖(∫ x, f x ∂ρ.toMeasure) - ∫ x, f x ∂σ.toMeasure‖ ≤ e := by
  have he (x : Hit) : mult fullValue x = x := Subtype.ext (one_mul x.val)
  simpa only [he] using h fullValue zero_lt_one

theorem Dist.add {τ : Law} {w : ℝ} (h : Dist ρ σ f e) (h' : Dist σ τ f w) :
    Dist ρ τ f (e+w) := by
  intro a ha
  have he := dist_triangle (∫ x, f (mult a x) ∂ρ.toMeasure)
    (∫ x, f (mult a x) ∂σ.toMeasure) (∫ x, f (mult a x) ∂τ.toMeasure)
  simp only [dist_eq_norm] at he
  exact he.trans (add_le_add (h a ha) (h' a ha))

theorem interchange (hf : Continuous f) (ρ σ : Law) (a : Hit) :
    (∫ x, f (mult a x) ∂(pushScalar mult_cont ρ σ).toMeasure) =
      ∫ y, ∫ x, f (mult (mult a y) x) ∂ρ.toMeasure ∂σ.toMeasure := by
  have he : (pushScalar mult_cont ρ σ).toMeasure =
      (ρ.toMeasure.prod σ.toMeasure).map (Function.uncurry mult) := rfl
  have hg : Continuous (fun x => f (mult a x)) := by unfold mult; fun_prop
  rw [he,integral_map mult_cont.measurable.aemeasurable hg.aestronglyMeasurable]
  apply (integral_prod_symm _ ((hg.comp mult_cont).integrable_of_hasCompactSupport
    (μ := ρ.toMeasure.prod σ.toMeasure) (HasCompactSupport.of_compactSpace _))).trans
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg f
  apply Subtype.ext
  simp only [Function.uncurry,mult]; ring

theorem Dist.mul {τ : Law} (h : Dist ρ σ f e) (hf : Continuous f) (hτ : Live τ) :
    Dist (pushScalar mult_cont ρ τ) (pushScalar mult_cont σ τ) f e := by
  intro a ha
  rw [interchange hf,interchange hf]
  have hi (P : Law) : Integrable (fun y => ∫ x, f (mult (mult a y) x) ∂P.toMeasure)
      τ.toMeasure := by
    have hc : Continuous (fun p : Hit × Hit => f (mult (mult a p.1) p.2)) := by
      unfold mult; fun_prop
    exact (hc.integrable_of_hasCompactSupport (μ := τ.toMeasure.prod P.toMeasure)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  rw [← integral_sub (hi ρ) (hi σ)]
  have he : ∀ᵐ y ∂τ.toMeasure,
      ‖(∫ x, f (mult (mult a y) x) ∂ρ.toMeasure) -
       (∫ x, f (mult (mult a y) x) ∂σ.toMeasure)‖ ≤ e :=
    hτ.mono fun y hy => h _ (mul_pos ha hy)
  simpa using norm_integral_le_of_norm_le_const he
theorem mult_swap (ρ σ : Law) :
    pushScalar mult_cont ρ σ = pushScalar mult_cont σ ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ.toMeasure.prod σ.toMeasure).map (Function.uncurry mult) =
    (σ.toMeasure.prod ρ.toMeasure).map (Function.uncurry mult)
  have he : Function.uncurry mult = Function.uncurry mult ∘ Prod.swap := by
    funext p
    exact Subtype.ext (mul_comm p.1.val p.2.val)
  conv_lhs => rw [he,← Measure.map_map mult_cont.measurable measurable_swap,
    Measure.prod_swap]

def retain (ρ : Law) := pushScalar avoid_cont ρ ρ

theorem Dist.fixed {P Q : Law} (h : Dist (retain P) (retain Q) f e)
    (hf : Continuous f) (hp : Regular P) (hq : Regular Q) (j : ℕ) :
    Dist (priorBranch P j) (priorBranch Q j) f (j*e) := by
  induction j with
  | zero =>
    intro a _
    simp [priorBranch]
  | succ j ih =>
    have h1 := ih.mul hf (τ := retain P) hp.avoid_safe.1
    have h2 := h.mul hf (τ := priorBranch Q j) (branch_pos hq j)
    rw [mult_swap (retain P),mult_swap (retain Q)] at h2
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h1.add h2

theorem mix_series (P : ℕ → Law) {d : ℝ} (hd : 0 ≤ d) (hf : Continuous f) :
    HasSum (fun j => (ER.poissonMass d j:ℂ) * ∫ x, f x ∂(P j).toMeasure)
      (∫ x, f x ∂(poissonMix d P).toMeasure) := by
  have hh := hf.integrable_of_hasCompactSupport (μ := (poissonMix d P).toMeasure)
    (HasCompactSupport.of_compactSpace _)
  change Integrable f (Measure.sum _) at hh
  apply (hasSum_integral_measure hh).congr_fun
  intro j
  rw [integral_smul_measure,max_eq_left hd,
    ENNReal.toReal_ofReal (ER.mass_nonneg hd _),Complex.real_smul]

theorem Dist.poisson {P Q : Law} (h : Dist (retain P) (retain Q) f e)
    (hf : Continuous f) (hp : Regular P) (hq : Regular Q) {d : ℝ} (hd : 0 ≤ d) :
    ‖(∫ x, f x ∂(armPrior d P).toMeasure) -
     (∫ x, f x ∂(armPrior d Q).toMeasure)‖ ≤ d*e := by
  apply ((mix_series (priorBranch P) hd hf).sub
    (mix_series (priorBranch Q) hd hf)).norm_le_of_bounded ((ER.mass_mean hd).mul_right e)
  intro j
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ER.mass_nonneg hd j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.fixed hf hp hq j).start (ER.mass_nonneg hd j)

end Response.SAT.Disk
#print axioms Response.SAT.Disk.Dist.poisson

module

public import ERReverseProduct
@[expose] public section

/-! The sign of a paid discrepancy defines a finite test on actual
word data. Its response to a changed word is at most the sum of
the corresponding conditional report discrepancies. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro
open scoped Classical

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    (Γ : Channel A) (p : Probe.Law A) (rev : A → A)
    (π : Probe.Law (J → A)) (i : J)

def children (u : J → A) (j : OtherPorts i) := rev (u j.val)

theorem factory_offer (sym : ∀ a, p.w (rev a) = p.w a)
    (a : A) (y : OtherPorts i → Posterior A) :
    factoryRaw p rev π i y a =
      ∑ u, (if u i = a then π.w u else 0)*offer p (children rev i u) y := by
  simp only [factoryRaw,ContinuousMap.coe_mk,reportWord,offer,likelihood,children,sym]

theorem finite_test (cal : Calibrated Γ p)
    (sym : ∀ a, p.w (rev a) = p.w a) (pos : ∀ a, 0 < p.w a)
    (a b : A) (c : ℝ) :
    ∃ g : (OtherPorts i → A) → ℝ, (∀ u, |g u| ≤ 1) ∧
      (∀ u v, g u - g v ≤ ∑ j, variation Γ p (u j) (v j)) ∧
      (∫ y, |factoryRaw p rev π i y a - c * factoryRaw p rev π i y b|
        ∂(ProbabilityMeasure.pi (fun _ : OtherPorts i => Γ)).toMeasure) =
        avg π (fun u => if u i = a then g (children rev i u) else 0) -
        c * avg π (fun u => if u i = b then g (children rev i u) else 0) := by
  let μ := (ProbabilityMeasure.pi (fun _ : OtherPorts i => Γ)).toMeasure
  let r := factoryRaw p rev π i
  let h (y : OtherPorts i → Posterior A) := r y a - c * r y b
  let f (y) := if 0 ≤ h y then (1:ℝ) else -1
  have cf : Measurable f := by
    have ch : Continuous h := ((continuous_apply a).comp r.continuous).sub
      (continuous_const.mul ((continuous_apply b).comp r.continuous))
    exact Measurable.ite (measurableSet_le measurable_const ch.measurable)
      measurable_const measurable_const
  have sf (y) : |f y| = 1 := by unfold f; split <;> norm_num
  have int {q : (OtherPorts i → Posterior A) → ℝ} (cq : Continuous q) :
      Integrable (fun y => q y * f y) μ := by
    refine (cq.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)).abs.mono'
      (cq.measurable.mul cf).aestronglyMeasurable ?_
    filter_upwards with y
    simp [Real.norm_eq_abs,sf]
  let g (u : OtherPorts i → A) := ∫ y, offer p u y * f y ∂μ
  have gi (u) : Integrable (fun y => offer p u y * f y) μ := int (offer_cont p u)
  refine ⟨g,?_,?_,?_⟩
  · intro u
    refine (abs_integral_le_integral_abs (μ:=μ) (f:=fun y => offer p u y * f y)).trans ?_
    simp only [abs_mul,sf,mul_one,abs_of_nonneg (offer_nn p _ _)]
    exact (offer_one Γ p cal pos u).le
  · intro u v
    unfold g
    rw [← integral_sub (gi u) (gi v)]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    simp only [← sub_mul,abs_mul,sf,mul_one]
    exact offer_bound Γ p cal pos u v
  have expand (s : A) : (∫ y, r y s * f y ∂μ) =
      avg π (fun u => if u i = s then g (children rev i u) else 0) := by
    have eq (y) : r y s * f y = ∑ u, (if u i = s then π.w u else 0) *
        (offer p (children rev i u) y * f y) := by
      rw [show r y s = _ from factory_offer p rev π i sym s y,sum_mul]
      simp only [mul_assoc]
    simp_rw [eq]
    rw [integral_finsetSum _ (fun u _ => (gi _).const_mul _),avg]
    apply sum_congr rfl
    intro u _
    rw [integral_const_mul]
    by_cases he : u i = s <;> simp [he,g]
  have ir (s : A) : Integrable (fun y => r y s * f y) μ :=
    int ((continuous_apply s).comp r.continuous)
  rw [← expand,← expand,← integral_const_mul,← integral_sub (ir a) ((ir b).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  change |h y| = r y a * f y - c * (r y b * f y)
  rw [← mul_assoc,← sub_mul]
  change |h y| = h y * f y
  unfold f
  split
  next ha => simp [abs_of_nonneg ha]
  next ha => simp [abs_of_neg (not_le.mp ha)]

#print axioms finite_test
end Response.ERLower.ReportFixed

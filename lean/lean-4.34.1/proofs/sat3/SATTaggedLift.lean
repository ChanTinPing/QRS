module

public import SATTaggedTaylor
@[expose] public section

/-! Realization of the Taylor estimate on a Poisson cloud. No conditioning,
arrival-time derivative or continuity of a path of laws is required. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval Law poissonMass)

def readLaw (g : UnitInterval → ℝ) (P : Law) (y : UnitInterval) : ℝ :=
  ∫ x, g (mult x y) ∂P.toMeasure

theorem readLaw_int {g : UnitInterval → ℝ} (hg : Continuous g) (P Q : Law) :
    Integrable (readLaw g P) Q.toMeasure :=
  (show Integrable (fun u : Input => g (mult u.1 u.2)) (independent P Q)
    from compact_int (hg.comp mult_cont)).integral_prod_right

theorem readLaw_eq {g : UnitInterval → ℝ} (hg : Continuous g) (P Q : Law) :
    (∫ y, readLaw g P y ∂Q.toMeasure) =
      ∫ x, g x ∂(pushScalar mult_cont P Q).toMeasure := by
  change _ = (∫ x, g x ∂(independent P Q).map (Function.uncurry mult))
  rw [integral_map mult_cont.measurable.aemeasurable hg.aestronglyMeasurable]
  exact (integral_prod_symm (fun u : Input => g (mult u.1 u.2))
    (show Integrable _ (independent P Q) from compact_int (hg.comp mult_cont))).symm

theorem readLaw_diff {g : UnitInterval → ℝ} (hg : Continuous g) {c : ℝ}
    (hs : ∀ x y : UnitInterval, g (mult x y) - g x ≤ c*(1-y.val)) (P Q : Law) :
    (∫ x, g x ∂(pushScalar mult_cont P Q).toMeasure) - (∫ x, g x ∂P.toMeasure) ≤
      c*(1-lawMoment Q 1) := by
  have hi : Integrable (fun y : UnitInterval => c*(1-y.val)) Q.toMeasure := compact_int (by fun_prop)
  have hl (y : UnitInterval) : readLaw g P y - (∫ x, g x ∂P.toMeasure) ≤ c*(1-y.val) := by
    unfold readLaw
    have hc : Continuous (fun x => g (mult x y)) :=
      hg.comp (mult_cont.comp (continuous_id.prodMk continuous_const))
    rw [← integral_sub (compact_int hc) (compact_int hg)]
    exact (integral_mono ((compact_int hc).sub (compact_int hg))
      (integrable_const _) (fun x => hs x y)).trans_eq (by simp)
  have h := integral_mono ((readLaw_int hg P Q).sub (integrable_const _)) hi hl
  simp only [Pi.sub_apply] at h
  rw [integral_sub (readLaw_int hg P Q) (integrable_const _),readLaw_eq hg P Q,
      integral_const,probReal_univ,one_smul,integral_const_mul,
      integral_sub (integrable_const _) (compact_int continuous_subtypeVal),
      integral_const,probReal_univ,one_smul] at h
  simpa only [lawMoment,pow_one] using h

theorem readLaw_second {g : UnitInterval → ℝ} (hg : Continuous g) {K : ℝ}
    (hs : ∀ x y z : UnitInterval,
      g (mult (mult x y) z) - g (mult x y) - (g (mult x z) - g x) ≤ K*(1-z.val)*(1-y.val))
    (P Q : Law) :
    (∫ x, g x ∂(pushScalar mult_cont (pushScalar mult_cont P Q) Q).toMeasure) -
      2*(∫ x, g x ∂(pushScalar mult_cont P Q).toMeasure) + (∫ x, g x ∂P.toMeasure) ≤
      K*(1-lawMoment Q 1)^2 := by
  let R := pushScalar mult_cont P Q
  let W := 1-lawMoment Q 1
  have hi : Integrable (fun z : UnitInterval => K*(1-z.val)*W) Q.toMeasure :=
    compact_int (by fun_prop)
  have hl (z : UnitInterval) :
      readLaw g R z - (∫ x, g x ∂R.toMeasure) - (readLaw g P z - (∫ x, g x ∂P.toMeasure)) ≤
        K*(1-z.val)*W := by
    have hc : Continuous (fun x => g (mult x z)) :=
      hg.comp (mult_cont.comp (continuous_id.prodMk continuous_const))
    have h := readLaw_diff (g:=fun x => g (mult x z) - g x) (hc.sub hg) (fun x y => hs x y z) P Q
    rw [integral_sub (compact_int hc) (compact_int hg),integral_sub (compact_int hc) (compact_int hg)] at h
    exact h
  have h := integral_mono (((readLaw_int hg R Q).sub (integrable_const _)).sub
    ((readLaw_int hg P Q).sub (integrable_const _))) hi hl
  rw [show ∀ f g : UnitInterval → ℝ, (∫ x, (f-g) x ∂Q.toMeasure) = ∫ x, f x - g x ∂Q.toMeasure from fun _ _ => rfl,
    integral_sub ((readLaw_int hg R Q).sub (integrable_const _))
      ((readLaw_int hg P Q).sub (integrable_const _))] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub (readLaw_int hg R Q) (integrable_const _),
    integral_sub (readLaw_int hg P Q) (integrable_const _),
    readLaw_eq hg R Q,readLaw_eq hg P Q,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,integral_mul_const,integral_const_mul,
    integral_sub (integrable_const _) (compact_int continuous_subtypeVal),
    integral_const,probReal_univ,one_smul] at h
  simp only [R,W,lawMoment,pow_one] at h ⊢
  linarith only [h]

#print axioms readLaw_second
end Response.SATSign.Tagged

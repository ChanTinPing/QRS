module

public import SATTaggedEndpoint
@[expose] public section

/-!
Pointwise replacement for arbitrary continuous scalar readouts.
The same density w is used for both the charged and omitted marks.
-/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval Law)

def paint (f g : UnitInterval → ℝ) (x : Input) : ℝ := f x.2 * g x.1

theorem paint_cont {f g : UnitInterval → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (paint f g) :=
  (hf.comp continuous_snd).mul (hg.comp continuous_fst)

def Prices (P : ChannelLaw) (w : Input → ℝ) (η : UnitInterval) (B : Law) : Prop :=
  ∀ g : UnitInterval → ℝ, Continuous g →
    η.val * (∫ x, g x ∂B.toMeasure) = ∫ u, w u * g u.1 ∂P.toMeasure

theorem split_read {P : ChannelLaw} {B : Law} {η : UnitInterval} {w : Input → ℝ}
    (hw : Continuous w) (hprice : Prices P w η B) {F : Input → ℝ} (hF : Continuous F) :
    (∫ u, F u ∂(jointly P).toMeasure) - (∫ u, F u ∂(apart P B η).toMeasure) =
    (∫ u, (F u - F (fullValue,u.2) - w u * (F (u.1,fullValue)-F (fullValue,fullValue)))
      ∂P.toMeasure) / 2 := by
  let g := fun v : UnitInterval => F (v,fullValue) - F (fullValue,fullValue)
  have hg : Continuous g := by unfold g; fun_prop
  have hwg : Integrable (fun u : Input => w u * g u.1) P.toMeasure :=
    compact_int (hw.mul (hg.comp continuous_fst))
  have hl : Integrable (fun u : Input => F (fullValue,u.2)) P.toMeasure := compact_int (by fun_prop)
  have h := hprice g hg
  unfold g at h
  rw [integral_sub (compact_int (by fun_prop)) (integrable_const _),integral_const,
    probReal_univ,one_smul] at h
  unfold jointly apart
  rw [mix_integral _ _ _ hF,mix_integral _ _ _ hF,mix_integral _ _ _ hF,
    leftOnly_int _ hF,rightOnly_int _ hF,
    integral_sub (show Integrable (fun u : Input => F u - F (fullValue,u.2)) P.toMeasure from (compact_int hF).sub hl) hwg, integral_sub (compact_int hF) hl]
  simp only [half,blank,ProbabilityMeasure.coe_mk,integral_dirac,g]
  linarith only [h]

theorem joint_le {P : ChannelLaw} {B : Law} {η : UnitInterval} {w : Input → ℝ}
    (hw : Continuous w) (hprice : Prices P w η B) {d : ℝ} (hd : 0 ≤ d)
    {f g : UnitInterval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hstep : ∀ (A a : UnitInterval) (u : Input),
      (f (mult A u.2) - w u * f A) * (g (mult a u.1) - g a) ≤ 0) :
    (∫ x, paint f g x ∂(highWeightedPoisson d P).toMeasure) ≤
      (∫ x, f x.2 ∂(highWeightedPoisson d P).toMeasure) *
      (∫ x, g x ∂(highProductPoisson (d*η.val) B).toMeasure) := by
  have hstep' (x : Input) :
      (∫ y, paint f g (join x y) ∂(jointly P).toMeasure) ≤
        ∫ y, paint f g (join x y) ∂(apart P B η).toMeasure := by
    rw [← sub_nonpos,split_read hw hprice (F:=fun y => paint f g (join x y)) ((paint_cont hf hg).comp (join_cont x))]
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply integral_nonpos
    intro u
    have hmul (a : UnitInterval) : mult a fullValue = a := by
      apply Subtype.ext
      simp only [mult,fullValue,mul_one]
    simp only [join,pairWith,paint,hmul,Pi.zero_apply]
    linarith only [hstep x.2 x.1 u]
  have h := poisson_replace (paint_cont hf hg) hstep' (2*d)
  rw [joint_endpoint hd,split_endpoint hd] at h
  refine h.trans_eq ?_
  let A := highWeightedPoisson d P
  let L := highProductPoisson (d*η.val) B
  change (∫ x, paint f g x ∂(coupled (leftOnly A) (rightOnly L)).map (pairWith mult)) = _
  rw [integral_map (pair_cont mult_cont).measurable.aemeasurable (paint_cont hf hg).aestronglyMeasurable]
  unfold coupled
  rw [show (leftOnly A).toMeasure = A.toMeasure.map (fun u => (fullValue,u.2)) from rfl,
      show (rightOnly L).toMeasure = L.toMeasure.map (fun u => (u,fullValue)) from rfl,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), integral_map (by fun_prop)
        (show Continuous (fun u => paint f g (pairWith mult u)) from (paint_cont hf hg).comp (pair_cont mult_cont)).aestronglyMeasurable]
  have aux (x : Input × UnitInterval) :
      paint f g (pairWith mult ((fullValue,x.1.2),(x.2,fullValue))) = f x.1.2 * g x.2 := by
    have hs (a : UnitInterval) : mult a fullValue = a := by
      apply Subtype.ext
      simp only [mult,fullValue,mul_one]
    have hs' (a : UnitInterval) : mult fullValue a = a := by
      apply Subtype.ext
      simp only [mult,fullValue,one_mul]
    simp only [paint,pairWith,hs,hs']
  refine Eq.trans ?_ (integral_prod_mul (μ:=A.toMeasure) (ν:=L.toMeasure) (fun u : Input => f u.2) g)
  exact integral_congr_ae (Filter.Eventually.of_forall aux)

#print axioms joint_le
end Response.SATSign.Tagged

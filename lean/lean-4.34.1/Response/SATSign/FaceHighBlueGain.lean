module

public import Response.SATSign.FaceHighBlueCommon
@[expose] public section

namespace Response.SATSign
set_option maxHeartbeats 600000
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

noncomputable def highBlueReply (g : UnitInterval→ℝ) (u : Input) : ℝ :=
  g (mult u.1 u.2)-g u.1

noncomputable def highBlueResponse (g : UnitInterval→ℝ) (P Q : Law) : ℝ :=
  ∫ u,highBlueReply g u ∂independent P Q

theorem highBlueReply_nonneg {g : UnitInterval→ℝ} (hDecr : Antitone g) (u : Input) :
    0≤highBlueReply g u := by
  unfold highBlueReply
  exact sub_nonneg.2 (hDecr (show mult u.1 u.2≤u.1 from
    mul_le_of_le_one_right u.1.property.1 u.2.property.2))

theorem highBlueResponse_nonneg {g : UnitInterval→ℝ} (hDecr : Antitone g) (P Q : Law) :
    0≤highBlueResponse g P Q := integral_nonneg (highBlueReply_nonneg hDecr)

private theorem highBlueReply_meas {g : UnitInterval→ℝ} (hg : Measurable g) :
    Measurable (highBlueReply g) :=
  (hg.comp mult_cont.measurable).sub (hg.comp measurable_fst)

private theorem highBlueReply_bdd {g : UnitInterval→ℝ} {C : ℝ} (hC : ∀ u,‖g u‖≤C) (u : Input) :
    ‖highBlueReply g u‖≤2*C := by
  unfold highBlueReply
  have h := norm_sub_le (g (mult u.1 u.2)) (g u.1)
  linarith only [h,hC (mult u.1 u.2),hC u.1]

/-- Integrate the pointwise ratio domination through the exact same
omitted-arm coupling. Its inverse survival is charged only once. -/
theorem highBlueResponse_join {g : UnitInterval→ℝ} (hg : Measurable g) (_hDecr : Antitone g)
    {C : ℝ} (hC : ∀ u,‖g u‖≤C)
    (P R Q : Law) (hI : Integrable invValue R.toMeasure)
    (hR : ∀ᵐ x ∂R.toMeasure,0<x.val)
    (hr : ∀ x y z : UnitInterval,0<y.val →
      highBlueReply g (mult x y,z) ≤ invValue y*highBlueReply g (x,z)) :
    highBlueResponse g (pushScalar mult_cont P R) Q≤
      (∫ y,invValue y ∂R.toMeasure)*highBlueResponse g P Q := by
  have hi (L : Law) : Integrable (highBlueReply g) (independent L Q) :=
    Integrable.of_bound (highBlueReply_meas hg).aestronglyMeasurable (2*C)
      (Filter.Eventually.of_forall (highBlueReply_bdd hC))
  let ψ (L : Law) (z : UnitInterval) := ∫ x,highBlueReply g (x,z) ∂L.toMeasure
  have hF (L : Law) : highBlueResponse g L Q=(∫ z,ψ L z ∂Q.toMeasure) :=
    integral_prod_symm _ (hi L)
  have hψI (L : Law) : Integrable (ψ L) Q.toMeasure := (hi L).integral_prod_right
  have hpoint (z : UnitInterval) : ψ (pushScalar mult_cont P R) z≤
      (∫ y,invValue y ∂R.toMeasure)*ψ P z := by
    have hm : Measurable (fun x:UnitInterval=>highBlueReply g (x,z)) :=
      (highBlueReply_meas hg).comp (measurable_id.prodMk measurable_const)
    have hn : Measurable (fun x:Input=>highBlueReply g (mult x.1 x.2,z)) :=
      hm.comp mult_cont.measurable
    change (∫ x,highBlueReply g (x,z) ∂(independent P R).map (Function.uncurry mult))≤_
    rw [integral_map mult_cont.measurable.aemeasurable hm.aestronglyMeasurable]
    have hK : Integrable (fun x:UnitInterval=>highBlueReply g (x,z)) P.toMeasure :=
      Integrable.of_bound hm.aestronglyMeasurable (2*C) (Filter.Eventually.of_forall fun x=>highBlueReply_bdd hC _)
    have hN : Integrable (fun x:Input=>highBlueReply g (mult x.1 x.2,z)) (independent P R) :=
      Integrable.of_bound hn.aestronglyMeasurable (2*C) (Filter.Eventually.of_forall fun x=>highBlueReply_bdd hC _)
    have hc : ∀ᵐ x:Input ∂independent P R,
        highBlueReply g (mult x.1 x.2,z)≤highBlueReply g (x.1,z)*invValue x.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd (μ:=P.toMeasure).ae hR] with u hu
      simpa only [mul_comm] using hr u.1 u.2 z hu
    have H := integral_mono_ae hN (hK.mul_prod hI) hc
    unfold independent at H
    rw [integral_prod_mul (fun u : UnitInterval=>highBlueReply g (u,z)) invValue] at H
    exact H.trans (le_of_eq (mul_comm _ _))
  rw [hF,hF]
  have h := integral_mono (hψI _) ((hψI _).const_mul (∫ y,invValue y ∂R.toMeasure)) hpoint
  rw [integral_const_mul] at h
  exact h

theorem highProduct_branchPos {Q : Law} (hQ : ∀ᵐ x ∂Q.toMeasure,0<x.val) (n : ℕ) :
    ∀ᵐ x ∂(highProductBranch Q n).toMeasure,0<x.val := by
  induction n with
  | zero =>
    change ∀ᵐ x ∂Measure.dirac fullValue,0<x.val
    simp [fullValue]
  | succ n ih =>
    let P := highProductBranch Q n
    have hm : (highProductBranch Q (n+1)).toMeasure =
        (independent P Q).map (Function.uncurry mult) := rfl
    rw [hm,ae_map_iff mult_cont.measurable.aemeasurable
      (measurableSet_lt measurable_const measurable_subtypeVal)]
    have hP' : ∀ᵐ p : UnitInterval × UnitInterval ∂independent P Q,0<p.1.val :=
      Measure.quasiMeasurePreserving_fst.ae ih
    have hQ' : ∀ᵐ p : UnitInterval × UnitInterval ∂independent P Q,0<p.2.val :=
      Measure.quasiMeasurePreserving_snd.ae hQ
    filter_upwards [hP',hQ'] with p hp hq
    exact mul_pos hp hq

theorem highProduct_poissonPos {Q : Law} (hQ : ∀ᵐ x ∂Q.toMeasure,0<x.val) (d : ℝ) :
    ∀ᵐ x ∂(highProductPoisson d Q).toMeasure,0<x.val := by
  change ∀ᵐ x ∂Measure.sum (fun n =>
    ENNReal.ofReal (Response.ER.poissonMass (max d 0) n) • (highProductBranch Q n).toMeasure), 0 < x.val
  exact Measure.ae_sum_iff.2 (fun n=>Measure.ae_smul_measure (highProduct_branchPos hQ n) _)

theorem highBlueResponse_is_increment {g : UnitInterval→ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ u,‖g u‖≤C) (P Q : Law) :
    highBlueResponse g P Q=
      (∫ u,g u ∂(pushScalar mult_cont P Q).toMeasure)-(∫ u,g u ∂P.toMeasure) := by
  have h₁ : Integrable (fun u:Input=>g (mult u.1 u.2)) (independent P Q) :=
    Integrable.of_bound (hg.comp mult_cont.measurable).aestronglyMeasurable C (Filter.Eventually.of_forall fun u=>hC _)
  have h₂ : Integrable (fun u:Input=>g u.1) (independent P Q) :=
    Integrable.of_bound (hg.comp measurable_fst).aestronglyMeasurable C (Filter.Eventually.of_forall fun u=>hC _)
  unfold highBlueResponse highBlueReply
  rw [integral_sub h₁ h₂]
  change (_ : ℝ)-_ = (∫ u,g u ∂(independent P Q).map (Function.uncurry mult))-(∫ u,g u ∂P.toMeasure)
  rw [integral_map mult_cont.measurable.aemeasurable hg.aestronglyMeasurable]
  congr 1
  simpa only [independent,mul_one,integral_const,probReal_univ,smul_eq_mul] using
    integral_prod_mul (μ:=P.toMeasure) (ν:=Q.toMeasure) g (fun _=>(1:ℝ))

/-- The quantitative part of the shared mark transport, for any bounded
decreasing test with the exact inverse-survival domination. -/
theorem highBlue_gain {g : UnitInterval→ℝ} (hg : Measurable g) (hDecr : Antitone g) {C : ℝ}
    (hC : ∀ u,‖g u‖≤C) (N Q : Law) {ρ : ℝ} (hρ : 0≤ρ)
    (hIQ : Integrable invValue Q.toMeasure) (hQ : ∀ᵐ x ∂Q.toMeasure,0<x.val)
    (hr : ∀ x y z : UnitInterval,0<y.val→
      highBlueReply g (mult x y,z) ≤ invValue y*highBlueReply g (x,z)) :
    let θ := ρ*((∫ x,invValue x ∂Q.toMeasure)-1)
    let A := pushScalar mult_cont N (highProductPoisson ρ Q)
    ρ*highBlueResponse g A Q*highBluePsi θ≤(∫ x,g x ∂A.toMeasure)-(∫ x,g x ∂N.toMeasure) := by
  let θ := ρ*((∫ x,invValue x ∂Q.toMeasure)-1)
  let A (u : ℝ) := pushScalar mult_cont N (highProductPoisson (ρ*u) Q)
  let F (u : ℝ) := ∫ x,g x ∂(A u).toMeasure
  let D := highBlueResponse g (A 1) Q
  have hθ : 0≤θ := by
    apply mul_nonneg hρ
    rw [sub_nonneg]
    have h := integral_mono_ae (integrable_const (1:ℝ)) hIQ (by
      filter_upwards [hQ] with u hu
      exact (one_le_inv₀ hu).2 u.property.2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hD := highBlueResponse_nonneg hDecr (A 1) Q
  have hs (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
      A (u+v)=pushScalar mult_cont (A u) (highProductPoisson (ρ*v) Q) := by
    apply highLaw_moments_ext
    intro j
    simp only [A,highProduct_pushMoment,highProduct_poissonMoment (mul_nonneg hρ hu),
      highProduct_poissonMoment (mul_nonneg hρ hv),highProduct_poissonMoment (mul_nonneg hρ (add_nonneg hu hv))]
    rw [mul_assoc (lawMoment N j),← Real.exp_add]
    congr 2
    ring
  have hs' (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
      A 1=pushScalar mult_cont (A u) (highProductPoisson (ρ*(1-u)) Q) := by
    simpa only [show u+(1-u)=1 by ring] using hs u (1-u) hu (sub_nonneg.2 hu')
  have hBase : A 0=N := by
    apply highLaw_moments_ext
    intro j
    change lawMoment (pushScalar mult_cont N (highProductPoisson (ρ*0) Q)) j=lawMoment N j
    rw [mul_zero,highProduct_pushMoment,highProduct_poissonMoment (le_refl (0:ℝ)),zero_mul,Real.exp_zero,mul_one]
  have hF := highBlue_telescoping F hθ hρ hD (by
    intro u h hu hh huv
    have hu' : u≤1 := by linarith
    have hR := highProduct_poissonInv hIQ (mul_nonneg hρ (sub_nonneg.2 hu'))
    have hp := highBlueResponse_join hg hDecr hC (A u) (highProductPoisson (ρ*(1-u)) Q) Q hR.1
      (highProduct_poissonPos hQ _) hr
    rw [← hs' u hu hu',hR.2,show ρ*(1-u)*((∫ x,invValue x ∂Q.toMeasure)-1) = θ*(1-u) by dsimp [θ]; ring] at hp
    have hcmp := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-θ*(1-u)))
    rw [← mul_assoc,← Real.exp_add,show -θ*(1-u)+θ*(1-u)=0 by ring,Real.exp_zero,one_mul] at hcmp
    have hsI := highPoisson_single_increment (A u) Q (mul_nonneg hρ hh) g hg hDecr hC
    rw [← highBlueResponse_is_increment hg hC,← hs u h hu hh] at hsI
    have hCoef : 0≤(ρ*h)*Real.exp (-(ρ*h)) := mul_nonneg (mul_nonneg hρ hh) (Real.exp_nonneg _)
    have H := (mul_le_mul_of_nonneg_left hcmp hCoef).trans hsI
    change _≤F (u+h)-F u
    unfold F
    convert H using 1
    rw [show -(ρ*h)= -h*ρ by ring]
    ring)
  simpa only [D,F,A,mul_one,hBase] using hF

end Response.SATSign

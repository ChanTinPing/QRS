module

public import Response.SATSign.FaceHighBlue
public import Response.SATSign.FaceHighStrips
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

abbrev HighTriple := Input×UnitInterval
abbrev HighTripleLaw := ProbabilityMeasure HighTriple

def highTripleMul (u : HighTriple×HighTriple) : HighTriple :=
  ((mult u.1.1.1 u.2.1.1,mult u.1.1.2 u.2.1.2),mult u.1.2 u.2.2)

theorem highTripleMul_meas : Measurable highTripleMul := by
  unfold highTripleMul mult
  fun_prop

noncomputable def highTriplePush (P Q : HighTripleLaw) : HighTripleLaw :=
  ⟨(P.toMeasure.prod Q.toMeasure).map highTripleMul,by
    constructor
    rw [Measure.map_apply highTripleMul_meas MeasurableSet.univ]
    simp⟩

noncomputable def highTripleBranch (P : HighTripleLaw) : ℕ→HighTripleLaw
  | 0 => ⟨Measure.dirac ((fullValue,fullValue),fullValue),inferInstance⟩
  | n+1 => highTriplePush (highTripleBranch P n) P

noncomputable def highTriplePoisson (d : ℝ) (P : HighTripleLaw) : HighTripleLaw :=
  poissonMix d (highTripleBranch P)

def highUnmarked (u : HighTriple) : Input := u.1
def highNoBlue (u : HighTriple) : Input := (u.1.1,u.2)

theorem highUnmarked_meas : Measurable highUnmarked := measurable_fst
theorem highNoBlue_meas : Measurable highNoBlue := measurable_fst.fst.prodMk measurable_snd

noncomputable def highTripleMap (P : HighTripleLaw) {k : HighTriple→Input} (hk : Measurable k) : ChannelLaw :=
  ⟨P.toMeasure.map k,by
    constructor
    rw [Measure.map_apply hk MeasurableSet.univ]
    simp⟩

theorem highTriple_mapBranch (P : HighTripleLaw) {k : HighTriple→Input} (hk : Measurable k)
    (h₀ : k ((fullValue,fullValue),fullValue)=(fullValue,fullValue))
    (hm : ∀ u, k (highTripleMul u)=pairWith mult (k u.1,k u.2)) (n : ℕ) :
    (highTripleBranch P n).toMeasure.map k=(highWeightedBranch (highTripleMap P hk) n).toMeasure := by
  induction n with
  | zero =>
    change (Measure.dirac _).map k=Measure.dirac _
    rw [Measure.map_dirac' hk,h₀]
  | succ n ih =>
    change (((highTripleBranch P n).toMeasure.prod P.toMeasure).map highTripleMul).map k =
      (coupled (highWeightedBranch (highTripleMap P hk) n) (highTripleMap P hk)).map (pairWith mult)
    rw [Measure.map_map hk highTripleMul_meas]
    unfold coupled
    change _=((highWeightedBranch _ n).toMeasure.prod (P.toMeasure.map k)).map (pairWith mult)
    rw [← ih,Measure.map_prod_map _ _ hk hk,
      Measure.map_map (pair_cont mult_cont).measurable (hk.prodMap hk)]
    congr 1
    exact funext hm

theorem highTriple_mapPoisson (P : HighTripleLaw) {k : HighTriple→Input} (hk : Measurable k)
    (h₀ : k ((fullValue,fullValue),fullValue)=(fullValue,fullValue))
    (hm : ∀ u, k (highTripleMul u)=pairWith mult (k u.1,k u.2)) (d : ℝ) :
    (highTriplePoisson d P).toMeasure.map k=(highWeightedPoisson d (highTripleMap P hk)).toMeasure := by
  change (Measure.sum (fun n=> _ • (highTripleBranch P n).toMeasure)).map k =
    Measure.sum (fun n=> _ • (highWeightedBranch (highTripleMap P hk) n).toMeasure)
  rw [Measure.map_sum hk.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul,highTriple_mapBranch P hk h₀ hm]
  exact hk.aemeasurable

/-- The same three-coordinate mark is used in both arms; the
no-blue product dominates the residual of the shared-hit event. -/
def highBlueGood (j : ℕ) (u : HighTriple) : Prop :=
  u.1.2.val*(1-(1-u.1.2.val)^j)≤u.2.val

theorem highTriple_productGood (j : ℕ) (u : HighTriple×HighTriple)
    (h₁ : highBlueGood j u.1) (h₂ : highBlueGood j u.2) :
    highBlueGood j (highTripleMul u) := by
  let A := u.1.1.2.val
  let D := u.2.1.2.val
  have hA := u.1.1.2.property
  have hD := u.2.1.2.property
  have hpa : 1-A∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 hA.2,sub_le_self _ hA.1⟩
  have hpd : 1-D∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 hD.2,sub_le_self _ hD.1⟩
  have hT := highBlue_two hpa hpd j
  rw [show (1-A)+(1-(1-A))*(1-D)=1-A*D by ring] at hT
  have hB : 1-(1-A*D)^j≤(1-(1-A)^j)*(1-(1-D)^j) := by nlinarith only [hT]
  change A*(1-(1-A)^j)≤u.1.2.val at h₁
  change D*(1-(1-D)^j)≤u.2.2.val at h₂
  have hA' : 0≤A*(1-(1-A)^j) := mul_nonneg hA.1 (sub_nonneg.2 (pow_le_one₀ hpa.1 hpa.2))
  have hD' : 0≤D*(1-(1-D)^j) := mul_nonneg hD.1 (sub_nonneg.2 (pow_le_one₀ hpd.1 hpd.2))
  have h := mul_le_mul h₁ h₂ hD' u.1.2.property.1
  change (A*D)*(1-(1-A*D)^j)≤u.1.2.val*u.2.2.val
  have hh := mul_le_mul_of_nonneg_left hB (mul_nonneg hA.1 hD.1)
  nlinarith only [h,hh]

theorem highBlueGood_meas (j : ℕ) : MeasurableSet {u | highBlueGood j u} := by
  unfold highBlueGood
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem highTriple_blueGood_poisson (j : ℕ) (P : HighTripleLaw)
    (hP : ∀ᵐ u ∂P.toMeasure,highBlueGood j u) (d : ℝ) :
    ∀ᵐ u ∂(highTriplePoisson d P).toMeasure,highBlueGood j u := by
  have hb (n : ℕ) : ∀ᵐ u ∂(highTripleBranch P n).toMeasure,highBlueGood j u := by
    induction n with
    | zero =>
      change ∀ᵐ u ∂Measure.dirac ((fullValue,fullValue),fullValue),highBlueGood j u
      apply (ae_dirac_iff (highBlueGood_meas j)).2
      simp [highBlueGood,fullValue]
    | succ n ih =>
      change ∀ᵐ u ∂((highTripleBranch P n).toMeasure.prod P.toMeasure).map highTripleMul,
        highBlueGood j u
      apply (ae_map_iff highTripleMul_meas.aemeasurable (highBlueGood_meas j)).2
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,Measure.quasiMeasurePreserving_snd.ae hP] with u h₁ h₂
      exact highTriple_productGood j u h₁ h₂
  change ∀ᵐ u ∂Measure.sum (fun n=> _ • (highTripleBranch P n).toMeasure),highBlueGood j u
  exact Measure.ae_sum_iff.2 (fun n=>Measure.ae_smul_measure (hb n) _)

theorem highTriple_blue_difference (j : ℕ) (P : HighTripleLaw)
    (hP : ∀ᵐ u ∂P.toMeasure,highBlueGood j u) (d : ℝ) (g : UnitInterval→ℝ)
    (hg : Measurable g) (hG : ∀ u,0≤g u) {C : ℝ} (hC : ∀ u,‖g u‖≤C) :
    let μ := (highTriplePoisson d P).toMeasure
    (∫ u,u.1.2.val*g u.1.1 ∂μ)-(∫ u,u.2.val*g u.1.1 ∂μ)≤
       ∫ u,u.1.2.val*(1-u.1.2.val)^j*g u.1.1 ∂μ := by
  let μ := (highTriplePoisson d P).toMeasure
  let A (u : HighTriple) := u.1.2.val*g u.1.1
  let B (u : HighTriple) := u.2.val*g u.1.1
  let f (u : HighTriple) := u.1.2.val*(1-u.1.2.val)^j*g u.1.1
  have hI (s : HighTriple→ℝ) (hs : Measurable s) (hS : ∀ x,s x∈Icc (0:ℝ) 1) :
      Integrable (fun u=>s u*g u.1.1) μ := by
    apply Integrable.of_bound (hs.mul (hg.comp measurable_fst.fst)).aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun u=> by
      change ‖s u*g u.1.1‖≤C
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hS u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hS u).2).trans (hC _)
  have hAi : Integrable A μ := hI _ (by fun_prop) (fun u=>u.1.2.property)
  have hBi : Integrable B μ := hI _ (by fun_prop) (fun u=>u.2.property)
  have hfi : Integrable f μ :=
    hI _ (by fun_prop) (fun u=>
      let h := u.1.2.property
      let z := sub_nonneg.2 h.2
      ⟨mul_nonneg h.1 (pow_nonneg z _),
        (mul_le_of_le_one_right h.1 (pow_le_one₀ z (sub_le_self _ h.1))).trans h.2⟩)
  have hD := integral_mono_ae (hAi.sub hBi) hfi (by
    filter_upwards [highTriple_blueGood_poisson j P hP d] with u hu
    have hh := mul_le_mul_of_nonneg_right hu (hG u.1.1)
    change u.1.2.val*g u.1.1-u.2.val*g u.1.1≤u.1.2.val*(1-u.1.2.val)^j*g u.1.1
    unfold highBlueGood at hu
    nlinarith only [hh])
  change (∫ u,A u-B u ∂μ)≤(∫ u,f u ∂μ) at hD
  rw [integral_sub hAi hBi] at hD
  exact hD

end Response.SATSign

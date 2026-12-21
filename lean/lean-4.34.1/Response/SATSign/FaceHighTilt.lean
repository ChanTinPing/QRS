module

public import Response.SATSign.FaceHighActual
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

/-- A product arm with an arbitrary mark, rather than a hard-coded
warning mark. It is useful for changing the intensity by a mark weight. -/
noncomputable def highProductBranch (P : Law) : ℕ→Law
  | 0 => ⟨Measure.dirac fullValue,inferInstance⟩
  | n+1 => pushScalar mult_cont (highProductBranch P n) P

noncomputable def highProductPoisson (d : ℝ) (P : Law) : Law :=
  poissonMix d (highProductBranch P)

/-- Product-weighted mark; first coordinate is the retained scalar
survival, second coordinate is a number in [0,1] multiplying its mass. -/
noncomputable def highWeightedBranch (P : ChannelLaw) : ℕ→ChannelLaw
  | 0 => ⟨Measure.dirac (fullValue,fullValue),inferInstance⟩
  | n+1 => pushPair mult_cont (highWeightedBranch P n) P

noncomputable def highWeightedPoisson (d : ℝ) (P : ChannelLaw) : ChannelLaw :=
  poissonMix d (highWeightedBranch P)

noncomputable def highWMoment (P : ChannelLaw) (j : ℕ) : ℝ :=
  ∫ x,x.2.val*x.1.val^j ∂P.toMeasure

theorem highProduct_pushMoment (P Q : Law) (j : ℕ) :
    lawMoment (pushScalar mult_cont P Q) j=lawMoment P j*lawMoment Q j := by
  have hf : Continuous (fun u:UnitInterval=>u.val^j) := continuous_subtypeVal.pow _
  unfold lawMoment
  change (∫ u:UnitInterval,u.val^j ∂(independent P Q).map (Function.uncurry mult))=_
  rw [integral_map mult_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  simpa only [independent,Function.uncurry,mult,mul_pow] using
    integral_prod_mul (μ:=P.toMeasure) (ν:=Q.toMeasure)
      (fun u:UnitInterval=>u.val^j) (fun u:UnitInterval=>u.val^j)

theorem highProduct_power (P : Law) (j n : ℕ) :
    lawMoment (highProductBranch P n) j=(lawMoment P j)^n := by
  induction n with
  | zero => simp [highProductBranch,lawMoment,fullValue]
  | succ n ih => rw [highProductBranch,highProduct_pushMoment,ih,pow_succ]

theorem highWeighted_pushMoment (P Q : ChannelLaw) (j : ℕ) :
    highWMoment (pushPair mult_cont P Q) j=highWMoment P j*highWMoment Q j := by
  have hf : Continuous (fun u:Input=>u.2.val*u.1.val^j) := by fun_prop
  unfold highWMoment
  change (∫ u:Input,u.2.val*u.1.val^j ∂(coupled P Q).map (pairWith mult))=_
  rw [integral_map (pair_cont mult_cont).measurable.aemeasurable hf.aestronglyMeasurable]
  have h (u : Input×Input) : (pairWith mult u).2.val*(pairWith mult u).1.val^j =
      (u.1.2.val*u.1.1.val^j)*(u.2.2.val*u.2.1.val^j) := by simp only [pairWith,mult,mul_pow]; ring
  simp only [h,coupled]
  exact integral_prod_mul (μ:=P.toMeasure) (ν:=Q.toMeasure)
    (fun u:Input=>u.2.val*u.1.val^j) (fun u:Input=>u.2.val*u.1.val^j)

theorem highWeighted_power (P : ChannelLaw) (j n : ℕ) :
    highWMoment (highWeightedBranch P n) j=(highWMoment P j)^n := by
  induction n with
  | zero => simp [highWeightedBranch,highWMoment,fullValue]
  | succ n ih => rw [highWeightedBranch,highWeighted_pushMoment,ih,pow_succ]

theorem highProduct_poissonMoment {d : ℝ} (hd : 0≤d) (P : Law) (j : ℕ) :
    lawMoment (highProductPoisson d P) j=Real.exp (d*(lawMoment P j-1)) := by
  have hf : Continuous (fun u:UnitInterval=>u.val^j) := continuous_subtypeVal.pow _
  have h := poisson_sum d (highProductBranch P) (compact_int hf)
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := lawMoment P j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*a)).mul_left (Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun fun n=>?_
  change Response.ER.poissonMass d n*lawMoment (highProductBranch P n) j =
    Real.exp (-d)*((d*a)^n/(n.factorial:ℝ))
  rw [highProduct_power,Response.ER.poissonMass,mul_pow]
  dsimp [a]
  ring

theorem highWeighted_poissonMoment {d : ℝ} (hd : 0≤d) (P : ChannelLaw) (j : ℕ) :
    highWMoment (highWeightedPoisson d P) j=Real.exp (d*(highWMoment P j-1)) := by
  have hf : Continuous (fun u:Input=>u.2.val*u.1.val^j) := by fun_prop
  have h := poisson_sum d (highWeightedBranch P) (compact_int hf)
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := highWMoment P j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*a)).mul_left (Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun fun n=>?_
  change Response.ER.poissonMass d n*highWMoment (highWeightedBranch P n) j =
    Real.exp (-d)*((d*a)^n/(n.factorial:ℝ))
  rw [highWeighted_power,Response.ER.poissonMass,mul_pow]
  dsimp [a]
  ring

theorem highLaw_moments_ext {P Q : Law} (h : ∀ n,lawMoment P n=lawMoment Q n) : P=Q := by
  apply Response.ER.moment_ext
  intro n
  have hrel (P : Law) : Response.ER.moment P n=∑ j∈range (n+1),
      (n.choose j:ℝ)*(-1:ℝ)^j*lawMoment P j := by
    have he (u : UnitInterval) : (1-u.val)^n=∑ j∈range (n+1),(n.choose j:ℝ)*(-1:ℝ)^j*u.val^j := by
      rw [sub_eq_add_neg,add_comm,add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_pow,mul_one,neg_pow]
      ring
    simp only [Response.ER.moment,he,lawMoment]
    rw [integral_finsetSum _ (fun j _ => Response.SAT.compact_int (by fun_prop : Continuous (fun u : UnitInterval =>
        (n.choose j:ℝ)*(-1:ℝ)^j*u.val^j)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  simp only [hrel,h]

theorem highWmass_nonneg (P : ChannelLaw) : 0≤highWMoment P 0 := by
  unfold highWMoment
  apply integral_nonneg
  intro u
  simp only [pow_zero,mul_one]
  exact u.2.property.1

/-- Weight the second coordinate, then keep only the first. -/
noncomputable def highTiltScalar (P : ChannelLaw) (h : 0<highWMoment P 0) : Law :=
  ⟨(byWeight P.toMeasure (fun x:Input=>x.2.val/highWMoment P 0)).map Prod.fst,by
    constructor
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,byWeight,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hi : Integrable (fun x:Input=>x.2.val/highWMoment P 0) P.toMeasure :=
      compact_int (by fun_prop)
    have hnn : 0≤ᵐ[P.toMeasure] (fun x:Input=>x.2.val/highWMoment P 0) :=
      Filter.Eventually.of_forall fun x=>div_nonneg x.2.property.1 h.le
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,integral_div]
    have he : (∫ x:Input,x.2.val ∂P.toMeasure)=highWMoment P 0 := by
      simp [highWMoment]
    rw [he,div_self h.ne',ENNReal.ofReal_one]⟩

theorem highTilt_test (P : ChannelLaw) (h : 0<highWMoment P 0)
    {g : UnitInterval→ℝ} (hg : Measurable g) :
    (∫ u,g u ∂(highTiltScalar P h).toMeasure) =
      (∫ u:Input,u.2.val*g u.1 ∂P.toMeasure)/highWMoment P 0 := by
  change (∫ u,g u ∂(byWeight P.toMeasure (fun x:Input=>x.2.val/highWMoment P 0)).map Prod.fst)=_
  rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
    weighted P.toMeasure (by fun_prop) (fun x=>div_nonneg x.2.property.1 h.le)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

theorem highTilt_moment (P : ChannelLaw) (h : 0<highWMoment P 0) (j : ℕ) :
    lawMoment (highTiltScalar P h) j=highWMoment P j/highWMoment P 0 :=
  highTilt_test P h (by fun_prop)

/-- Exact product tilt commutes with finite-rate Poisson mixing, provided
the Poisson intensity is also multiplied by the old mean mark weight.
This is an equality of probability laws, hence holds for any measurable
test, not just the polynomial tests proving it. -/
theorem highTilt_poisson {d : ℝ} (hd : 0≤d) (P : ChannelLaw)
    (h : 0<highWMoment P 0)
    (h' : 0<highWMoment (highWeightedPoisson d P) 0) :
    highTiltScalar (highWeightedPoisson d P) h'=
      highProductPoisson (d*highWMoment P 0) (highTiltScalar P h) := by
  apply highLaw_moments_ext
  intro j
  rw [highTilt_moment,highWeighted_poissonMoment hd,highWeighted_poissonMoment hd,
    highProduct_poissonMoment (mul_nonneg hd h.le),highTilt_moment,← Real.exp_sub]
  congr 1
  field_simp [h.ne']
  ring

/-- Independent Poisson splitting, after projecting onto the
multiplicative survival. The weighted raw-moment relation is the only
mark-law input; it is linear in the intensity, not in the normalized
probability law. -/
theorem highPoisson_split {d d₁ d₂ : ℝ} (hd : 0≤d) (h₁ : 0≤d₁) (h₂ : 0≤d₂)
    (P Q₁ Q₂ : Law)
    (hmark : ∀ j,d*(lawMoment P j-1)=d₁*(lawMoment Q₁ j-1)+d₂*(lawMoment Q₂ j-1)) :
    highProductPoisson d P=
      pushScalar mult_cont (highProductPoisson d₁ Q₁) (highProductPoisson d₂ Q₂) := by
  apply highLaw_moments_ext
  intro j
  rw [highProduct_pushMoment,highProduct_poissonMoment hd,highProduct_poissonMoment h₁,
    highProduct_poissonMoment h₂,← Real.exp_add,hmark]

/-- A product with the independent omitted arm only decreases survival:
any bounded decreasing test increases, under the same coupling. -/
theorem highPoisson_decreasing_test (P Q : Law) (g : UnitInterval→ℝ)
    (hg : Measurable g) (ha : Antitone g)
    {B : ℝ} (hB : ∀ u,‖g u‖≤B) :
    (∫ u,g u ∂P.toMeasure)≤∫ u,g u ∂(pushScalar mult_cont P Q).toMeasure := by
  have hI : Integrable g P.toMeasure := Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hJ : Integrable (fun u:Input=>g (mult u.1 u.2)) (independent P Q) :=
    Integrable.of_bound (hg.comp mult_cont.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun u=>hB _)
  have I : Integrable (fun u:Input=>g u.1) (independent P Q) := hI.comp_fst (ν:=Q.toMeasure)
  have h := integral_mono I hJ (fun u=>ha (show mult u.1 u.2≤u.1 from
    (mul_le_of_le_one_right u.1.property.1 u.2.property.2)))
  have hl : (∫ u:Input,g u.1 ∂independent P Q)=(∫ u,g u ∂P.toMeasure) := by
    simpa only [independent,mul_one,integral_const,probReal_univ,smul_eq_mul] using
      integral_prod_mul (μ:=P.toMeasure) (ν:=Q.toMeasure) g (fun _=>(1:ℝ))
  have hr : (∫ u,g u ∂(pushScalar mult_cont P Q).toMeasure)=(∫ u:Input,g (mult u.1 u.2) ∂independent P Q) := by
    change (∫ u,g u ∂(independent P Q).map (Function.uncurry mult))=_
    exact integral_map mult_cont.measurable.aemeasurable hg.aestronglyMeasurable
  rwa [hl,← hr] at h

set_option maxHeartbeats 600000 in
/-- One-step lower bound without differentiating a Poisson series.
Discard the nonnegative increments from two or more added marks and
keep the exact intensity times its zero-event probability. -/
theorem highPoisson_single_increment (P Q : Law) {d : ℝ} (hd : 0≤d)
    (g : UnitInterval→ℝ) (hg : Measurable g) (hdec : Antitone g)
    {B : ℝ} (hB : ∀ u,‖g u‖≤B) :
    d*Real.exp (-d)*((∫ u,g u ∂(pushScalar mult_cont P Q).toMeasure)-(∫ u,g u ∂P.toMeasure)) ≤
      (∫ u,g u ∂(pushScalar mult_cont P (highProductPoisson d Q)).toMeasure)-(∫ u,g u ∂P.toMeasure) := by
  let k (x : UnitInterval) := ∫ u,g (mult u x) ∂P.toMeasure
  have kM : Measurable k := by
    have hm : Measurable (fun u:Input=>g (mult u.1 u.2)) := hg.comp mult_cont.measurable
    change Measurable (fun x : UnitInterval => ∫ u : UnitInterval, g (mult u x) ∂P.toMeasure)
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := P.toMeasure)).measurable
  have hk (x : UnitInterval) : ‖k x‖≤B := by
    have he : (∫ _ : UnitInterval,B ∂P.toMeasure)=B := by rw [integral_const,probReal_univ,one_smul]
    rw [← he]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _=>norm_nonneg _)
      (integrable_const B) (Filter.Eventually.of_forall fun u=>hB (mult u x)))
  have hkge (x : UnitInterval) : (∫ u,g u ∂P.toMeasure)≤k x := by
    apply integral_mono
      (Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB))
      (Integrable.of_bound ((hg.comp (mult_cont.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable) B
        (Filter.Eventually.of_forall fun u=>hB (mult u x)))
    intro u
    exact hdec (show mult u x≤u from mul_le_of_le_one_right u.property.1 x.property.2)
  let C : ℝ := ∫ u,g u ∂P.toMeasure
  have hKK (L : Law) : (∫ u,g u ∂(pushScalar mult_cont P L).toMeasure)=∫ x,k x ∂L.toMeasure := by
    change (∫ u,g u ∂(independent P L).map (Function.uncurry mult))=_
    rw [integral_map mult_cont.measurable.aemeasurable hg.aestronglyMeasurable]
    exact integral_prod_symm _ (Integrable.of_bound
      (hg.comp mult_cont.measurable).aestronglyMeasurable B (Filter.Eventually.of_forall fun u=>hB _))
  have hkI (L : Law) : Integrable k L.toMeasure :=
    Integrable.of_bound kM.aestronglyMeasurable B (Filter.Eventually.of_forall hk)
  have hC (L : Law) : (∫ x,k x-C ∂L.toMeasure)=(∫ x,k x ∂L.toMeasure)-C := by
    rw [integral_sub (hkI L) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hInt : Integrable (fun x=>k x-C) (highProductPoisson d Q).toMeasure := (hkI _).sub (integrable_const C)
  have hs := poisson_sum d (highProductBranch Q) hInt
  simp only [max_eq_left hd] at hs
  have H := hs.summable.sum_le_tsum {1} (fun n _=>mul_nonneg
    (Response.ER.mass_nonneg hd _) (integral_nonneg (show ∀ x,0≤k x-C from fun x=>sub_nonneg.2 (hkge x))))
  rw [hs.tsum_eq,Finset.sum_singleton] at H
  have h1 : highProductBranch Q 1=Q := by
    apply highLaw_moments_ext
    intro j
    simp [highProduct_power]
  change Response.ER.poissonMass d 1*(∫ x,k x-C ∂(highProductBranch Q 1).toMeasure)≤
      ∫ x,k x-C ∂(highProductPoisson d Q).toMeasure at H
  rw [h1,hC,hC,← hKK,← hKK] at H
  simpa [Response.ER.poissonMass,mul_comm] using H

theorem highProduct_pushInv {P Q : Law} (hP : Integrable invValue P.toMeasure)
    (hQ : Integrable invValue Q.toMeasure) :
    Integrable invValue (pushScalar mult_cont P Q).toMeasure ∧
      (∫ x,invValue x ∂(pushScalar mult_cont P Q).toMeasure)=
        (∫ x,invValue x ∂P.toMeasure)*(∫ x,invValue x ∂Q.toMeasure) := by
  have hm : (pushScalar mult_cont P Q).toMeasure=(independent P Q).map (Function.uncurry mult) := rfl
  have he : (fun u:Input=>invValue (mult u.1 u.2))=(fun u=>invValue u.1*invValue u.2) :=
    funext fun u=>mul_inv _ _
  rw [hm]
  constructor
  · apply (integrable_map_measure invValue_meas.aestronglyMeasurable mult_cont.measurable.aemeasurable).2
    change Integrable (fun u:Input=>invValue (mult u.1 u.2)) (independent P Q)
    rw [he]
    exact hP.mul_prod hQ
  · rw [integral_map mult_cont.measurable.aemeasurable invValue_meas.aestronglyMeasurable]
    simp only [Function.uncurry,he,independent]
    exact integral_prod_mul invValue invValue

theorem highProduct_branchInv {P : Law} (hP : Integrable invValue P.toMeasure) (n : ℕ) :
    Integrable invValue (highProductBranch P n).toMeasure ∧
      (∫ x,invValue x ∂(highProductBranch P n).toMeasure)=(∫ x,invValue x ∂P.toMeasure)^n := by
  induction n with
  | zero =>
    change Integrable invValue (Measure.dirac fullValue) ∧ (∫ x,invValue x ∂Measure.dirac fullValue)=_
    exact ⟨integrable_dirac (by simp), by simp [invValue,fullValue]⟩
  | succ n ih =>
    rw [highProductBranch]
    have h := highProduct_pushInv ih.1 hP
    exact ⟨h.1,by rw [h.2,ih.2,pow_succ]⟩

theorem highProduct_poissonInv {P : Law} (hP : Integrable invValue P.toMeasure) {d : ℝ} (hd : 0≤d) :
    Integrable invValue (highProductPoisson d P).toMeasure ∧
      (∫ x,invValue x ∂(highProductPoisson d P).toMeasure)=Real.exp
        (d*((∫ x,invValue x ∂P.toMeasure)-1)) := by
  let A := ∫ x,invValue x ∂P.toMeasure
  have hh := highProduct_branchInv hP
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*A)).mul_left (Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*A=d*(A-1) by ring] at hs
  have he (n : ℕ) :
      Response.ER.poissonMass d n*(∫ x,invValue x ∂(highProductBranch P n).toMeasure)=
      Real.exp (-d)*((d*A)^n/(n.factorial:ℝ)) := by
    rw [(hh n).2,Response.ER.poissonMass,mul_pow]
    dsimp [A]
    ring
  have hInt : Integrable invValue (highProductPoisson d P).toMeasure := by
    change Integrable invValue (Measure.sum (fun n =>
      ENNReal.ofReal (Response.ER.poissonMass (max d 0) n) • (highProductBranch P n).toMeasure))
    rw [max_eq_left hd]
    apply integrable_sum_measure
    · intro n; exact (hh n).1.smul_measure ENNReal.ofReal_ne_top
    · simp_rw [Real.norm_eq_abs,abs_of_nonneg (invValue_nonneg _)]
      simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (Response.ER.mass_nonneg hd _),
        smul_eq_mul,he]
      exact hs.summable
  have hsum := poisson_sum d (highProductBranch P) hInt
  rw [max_eq_left hd] at hsum
  exact ⟨hInt,hsum.unique (hs.congr_fun fun n=>he n)⟩

end Response.SATSign

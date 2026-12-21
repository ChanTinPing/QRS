module

public import Response.SATSign.FaceHighMarkTriple
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

/-- Store both the original posterior survival and the surviving mass
after testing all replicas for a common warning, using the same mark. -/
def highBlueLift (j : ℕ) (u : Input) : HighTriple :=
  (u,⟨u.2.val*(1-(1-u.2.val)^j),by
    have hA := u.2.property
    have hS : 1-u.2.val∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 hA.2,sub_le_self _ hA.1⟩
    exact ⟨mul_nonneg hA.1 (sub_nonneg.2 (pow_le_one₀ hS.1 hS.2)),
      (mul_le_of_le_one_right hA.1 (sub_le_self _ (pow_nonneg hS.1 j))).trans hA.2⟩⟩)

def highBluePart (j : ℕ) (u : Input) : Input :=
  (u.1,⟨u.2.val*(1-u.2.val)^j,
    mul_nonneg u.2.property.1 (pow_nonneg (sub_nonneg.2 u.2.property.2) _),
    (mul_le_of_le_one_right u.2.property.1
      (pow_le_one₀ (sub_nonneg.2 u.2.property.2) (sub_le_self _ u.2.property.1))).trans u.2.property.2⟩)

theorem highBlueLift_meas (j : ℕ) : Measurable (highBlueLift j) := by
  unfold highBlueLift
  fun_prop

theorem highBluePart_meas (j : ℕ) : Measurable (highBluePart j) := by
  unfold highBluePart
  fun_prop

noncomputable def highMapMark (P : ChannelLaw) {f : Input→Input} (hf : Measurable f) : ChannelLaw :=
  ⟨P.toMeasure.map f,by
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp⟩

noncomputable def highBlueMark (j : ℕ) (P : ChannelLaw) : ChannelLaw :=
  highMapMark P (highBluePart_meas j)

noncomputable def highRetainedMark (j : ℕ) (P : ChannelLaw) : ChannelLaw :=
  highMapMark P (highNoBlue_meas.comp (highBlueLift_meas j))

theorem highBlue_mark_moment_split (j : ℕ) (P : ChannelLaw) (n : ℕ) :
    highWMoment P n=highWMoment (highRetainedMark j P) n+highWMoment (highBlueMark j P) n := by
  let g (u : Input) := u.2.val*u.1.val^n
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hBlue : (highBlueMark j P).toMeasure=P.toMeasure.map (highBluePart j) := rfl
  have hRet : (highRetainedMark j P).toMeasure=P.toMeasure.map (highNoBlue ∘ highBlueLift j) := rfl
  change (∫ x,g x ∂P.toMeasure)=(∫ x,g x ∂(highRetainedMark j P).toMeasure)+
    (∫ x,g x ∂(highBlueMark j P).toMeasure)
  rw [hRet,hBlue,integral_map (highNoBlue_meas.comp (highBlueLift_meas j)).aemeasurable hg.aestronglyMeasurable,
    integral_map (highBluePart_meas j).aemeasurable hg.aestronglyMeasurable]
  have hRetI : Integrable (fun u=>g ((highNoBlue ∘ highBlueLift j) u)) P.toMeasure := compact_int (by
    unfold g highNoBlue highBlueLift Function.comp
    fun_prop)
  have hBlueI : Integrable (fun u=>g (highBluePart j u)) P.toMeasure := compact_int (by
    unfold g highBluePart
    fun_prop)
  rw [← integral_add hRetI hBlueI]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [g,Function.comp_apply,highNoBlue,highBlueLift,highBluePart]
  ring

/-- Exact split of the tilted prior survival into its retained and blue
arms, with intensities computed from the literal per-mark masses. -/
theorem highBlue_poisson_split (j : ℕ) (P : ChannelLaw) {d : ℝ} (hd : 0≤d)
    (hP : 0<highWMoment P 0)
    (h₁ : 0<highWMoment (highRetainedMark j P) 0)
    (h₂ : 0<highWMoment (highBlueMark j P) 0) :
    highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)=
      pushScalar mult_cont
       (highProductPoisson (d*highWMoment (highRetainedMark j P) 0) (highTiltScalar _ h₁))
       (highProductPoisson (d*highWMoment (highBlueMark j P) 0) (highTiltScalar _ h₂)) := by
  apply highPoisson_split (mul_nonneg hd hP.le) (mul_nonneg hd h₁.le) (mul_nonneg hd h₂.le)
  intro n
  rw [highTilt_moment,highTilt_moment,highTilt_moment]
  have hE (v b : ℝ) (hb : 0<b) : (d*b)*(v/b-1)=d*(v-b) := by field_simp [hb.ne']
  rw [hE _ _ hP,hE _ _ h₁,hE _ _ h₂,highBlue_mark_moment_split j P n,highBlue_mark_moment_split j P 0]
  ring

/-- The common-blue event lower bound, using the original unweighted
arm in the left read. The input and the no-blue law are not sampled on
different, uncorrelated mark lists for this step. -/
theorem highBlue_actualDifference (j : ℕ) (P : ChannelLaw) (d : ℝ) (g : UnitInterval→ℝ)
    (hg : Measurable g) (hG : ∀ u,0≤g u) {C : ℝ} (hC : ∀ u,‖g u‖≤C) :
    let law := (highWeightedPoisson d P).toMeasure
    let noBlue := (highWeightedPoisson d (highRetainedMark j P)).toMeasure
    (∫ u:Input,u.2.val*g u.1 ∂law)-(∫ u:Input,u.2.val*g u.1 ∂noBlue)≤
      ∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂law := by
  let Q : HighTripleLaw := ⟨P.toMeasure.map (highBlueLift j),by
    constructor
    rw [Measure.map_apply (highBlueLift_meas j) MeasurableSet.univ]
    simp⟩
  have hQ : ∀ᵐ u ∂Q.toMeasure,highBlueGood j u := by
    change ∀ᵐ u ∂P.toMeasure.map (highBlueLift j),highBlueGood j u
    exact (ae_map_iff (highBlueLift_meas j).aemeasurable (highBlueGood_meas j)).2
      (Filter.Eventually.of_forall fun u=>show _≤_ from le_rfl)
  have H := highTriple_blue_difference j Q hQ d g hg hG hC
  let ν := (highTriplePoisson d Q).toMeasure
  have hP : highTripleMap Q highUnmarked_meas=P := by
    apply Subtype.ext
    change (P.toMeasure.map (highBlueLift j)).map highUnmarked=P.toMeasure
    rw [Measure.map_map highUnmarked_meas (highBlueLift_meas j)]
    exact Measure.map_id
  have hRet : highTripleMap Q highNoBlue_meas=highRetainedMark j P := by
    apply Subtype.ext
    change (P.toMeasure.map (highBlueLift j)).map highNoBlue=P.toMeasure.map (highNoBlue ∘ highBlueLift j)
    exact Measure.map_map highNoBlue_meas (highBlueLift_meas j)
  have hm₁ : ν.map highUnmarked=(highWeightedPoisson d P).toMeasure := by
    rw [highTriple_mapPoisson Q highUnmarked_meas rfl (fun _=>rfl),hP]
  have hm₂ : ν.map highNoBlue=(highWeightedPoisson d (highRetainedMark j P)).toMeasure := by
    rw [highTriple_mapPoisson Q highNoBlue_meas rfl (fun _=>rfl),hRet]
  dsimp only
  rw [← hm₁,← hm₂,integral_map highUnmarked_meas.aemeasurable (by fun_prop : Measurable (fun u:Input=>u.2.val*g u.1)).aestronglyMeasurable,
    integral_map highNoBlue_meas.aemeasurable (by fun_prop : Measurable (fun u:Input=>u.2.val*g u.1)).aestronglyMeasurable,
    integral_map highUnmarked_meas.aemeasurable (by fun_prop : Measurable (fun u:Input=>u.2.val*(1-u.2.val)^j*g u.1)).aestronglyMeasurable]
  exact H

end Response.SATSign

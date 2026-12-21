module

public import SATReverseBareCodeKraft
public import SATEnergyPoissonCampbellNonnegative
@[expose] public section

/-! Expected true length of the same signed bare-tree encoding.
Campbell marks one physical clause in an actual Poisson arm; all
counts and labelled occurrences are retained. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem poissonArmCodeLength_mean {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {d : ℝ} (hd : 0≤d) (L : X→ℕ) (hL : Measurable L) :
    (∫⁻ a,(armCodeLength L a:ℝ≥0∞) ∂(countedPoisson d μ).toMeasure) =
      1+ENNReal.ofReal d*(1+∫⁻ x,(L x:ℝ≥0∞) ∂μ.toMeasure) := by
  let W := fun p : X×CountedReport X => 1+(L p.1:ℝ≥0∞)
  have hC : Measurable (fun x => (L x:ℝ≥0∞)) := (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hL
  have hW : Measurable W := measurable_const.add (hC.comp measurable_fst)
  have he : (fun a => (armCodeLength L a:ℝ≥0∞)) = fun a => 1+countedMark W a := by
    funext a
    rcases a with ⟨k,v⟩
    cases k with
    | zero => simp [armCodeLength,countedMark]
    | succ k =>
      simp only [armCodeLength,countedMark,Nat.cast_add,Nat.cast_one,Nat.cast_sum,W,
        Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one]
      ac_rfl
  rw [he,lintegral_add_left measurable_const,lintegral_one,measure_univ,
    countedPoisson_mark_lintegral μ hd W hW]
  have hP := lintegral_map (μ:=μ.toMeasure.prod (countedPoisson d μ).toMeasure)
    (f:=fun x : X=>1+(L x:ℝ≥0∞)) (measurable_const.add hC) measurable_fst
  change _ = (∫⁻ p,W p ∂μ.toMeasure.prod (countedPoisson d μ).toMeasure) at hP
  rw [← hP,Measure.map_fst_prod,measure_univ,one_smul,lintegral_add_left measurable_const,
    lintegral_one,measure_univ]

def bareWindowLength (n : ℕ) (p : FieldWindow n) : ℝ≥0∞ :=
  (bareCodeLength n (readBareShape n p):ℝ≥0∞)

theorem bareWindowLength_measurable (n : ℕ) : Measurable (bareWindowLength n) :=
  (measurable_of_countable (fun p : BareShape n => (bareCodeLength n p:ℝ≥0∞))).comp
    (readBareShape_measurable n)

def trueBareCodeMean (n : ℕ) : ℝ≥0∞ := ∫⁻ p,bareWindowLength n p ∂(bareWindowLaw n).toMeasure

theorem trueBareCodeMean_succ (n : ℕ) :
    trueBareCodeMean (n+1) =
      2*(1+ENNReal.ofReal Boundary.rate*(1+2*trueBareCodeMean n)) := by
  let μ := (bareWindowLaw n).toMeasure
  let C : ProbabilityMeasure (FieldWindow n×FieldWindow n) := ⟨μ.prod μ,inferInstance⟩
  let Q := (countedPoisson Boundary.rate C).toMeasure
  let L := fun p : FieldWindow n×FieldWindow n =>
    bareCodeLength n (readBareShape n p.1)+bareCodeLength n (readBareShape n p.2)
  have hLM₁ : Measurable (fun p : FieldWindow n => bareCodeLength n (readBareShape n p)) :=
    (measurable_of_countable _).comp (readBareShape_measurable n)
  have hL' : Measurable L :=
    (hLM₁.comp measurable_fst).add (hLM₁.comp measurable_snd)
  let a := fun r : CountedReport (FieldWindow n×FieldWindow n) => (armCodeLength L r:ℝ≥0∞)
  have haM : Measurable a := by
    apply measurable_of_sigma_components
    intro k
    simp only [a,armCodeLength,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    have hJ (j : Fin k) : Measurable (fun v : Fin k→FieldWindow n×FieldWindow n =>
        (L (v j):ℝ≥0∞)) := ((measurable_of_countable (fun n : ℕ =>
          (n:ℝ≥0∞))).comp hL').comp (measurable_pi_apply j)
    exact (show Measurable (fun _ : Fin k→FieldWindow n×FieldWindow n => (k:ℝ≥0∞)+1)
        from measurable_const).add (Finset.measurable_sum Finset.univ (fun j _=>hJ j))
  have hD (p : FieldWindow (n+1)) : bareWindowLength (n+1) p=a p.1+a p.2 := by
    unfold bareWindowLength
    rw [show bareCodeLength (n+1) (readBareShape (n+1) p)=
        armCodeLength L p.1+armCodeLength L p.2 from rfl,Nat.cast_add]
  change (∫⁻ p,bareWindowLength (n+1) p ∂Q.prod Q)=_
  have eF := lintegral_map (μ:=Q.prod Q) haM measurable_fst
  have eS := lintegral_map (μ:=Q.prod Q) haM measurable_snd
  simp only [Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul] at eF eS
  simp_rw [hD]
  have haMF : Measurable (fun p : CountedReport (FieldWindow n×FieldWindow n)×CountedReport
      (FieldWindow n×FieldWindow n) => a p.1) := haM.comp measurable_fst
  rw [lintegral_add_left haMF,← eF,← eS,← two_mul,
    poissonArmCodeLength_mean C Boundary.rate_pos.le L hL']
  have hF := lintegral_map (μ:=μ.prod μ) (bareWindowLength_measurable n) measurable_fst
  have hS := lintegral_map (μ:=μ.prod μ) (bareWindowLength_measurable n) measurable_snd
  simp only [Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul] at hF hS
  have hT : (∫⁻ p,(L p:ℝ≥0∞) ∂μ.prod μ)=2*trueBareCodeMean n := by
    simp only [L,Nat.cast_add]
    change (∫⁻ p,bareWindowLength n p.1+bareWindowLength n p.2 ∂μ.prod μ)=_
    have hLM : Measurable (fun p : FieldWindow n×FieldWindow n=>bareWindowLength n p.1) :=
      (bareWindowLength_measurable n).comp measurable_fst
    rw [lintegral_add_left hLM,← hF,← hS,← two_mul]
    rfl
  rw [show C.toMeasure=μ.prod μ from rfl,hT]

theorem trueBareCodeMean_finite (n : ℕ) : trueBareCodeMean n≠∞ := by
  induction n with
  | zero => simp [trueBareCodeMean,bareWindowLength,bareCodeLength]
  | succ n ih =>
    rw [trueBareCodeMean_succ]
    exact (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top (by norm_num) ih.lt_top⟩)⟩)).ne

#print axioms trueBareCodeMean_succ
#print axioms trueBareCodeMean_finite
end Response.SATModel.ReverseReport


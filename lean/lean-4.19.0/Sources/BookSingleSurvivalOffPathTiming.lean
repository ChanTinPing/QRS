module

public import BookSingleSurvivalOffPathEnvelope
public import BookSingleSurvivalOrderedMass
public import BookSingleSurvivalWitnessMass
public import BookPrivateCavityTape
@[expose] public section

/-!
# Integrating the allocated path envelope

The private raw clock law is Lebesgue on (0,1]. Each weighted coordinate
has mass log(1+2D)/(2D). Under strict monotonicity inside each of the
three disjoint segments, the factorial denominators are exact.
-/
namespace JSP960.BookSingleSurvival.OffPathTiming
open MeasureTheory Set
open OffPathEnvelope WitnessMass OrderedMass
open JSP960.BookPrivateCavity
open scoped BigOperators ENNReal
noncomputable section

theorem weight_continuousOn {D : ℝ} (hD : 0 ≤ D) :
    ContinuousOn (weight D) (Icc (0:ℝ) 1) := by
  unfold weight
  apply (show Continuous (fun x : ℝ => 1 + 2 * D * x) by fun_prop).continuousOn.inv₀
  intro x hx
  have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) hx.1
  linarith

theorem weight_intervalIntegral {D : ℝ} (hD : 0 < D) :
    (∫ t in (0:ℝ)..1, weight D t) = timeBudget D := by
  have h0 : (0:ℝ) ≤ 1 := by norm_num
  have hInt : IntervalIntegrable (weight D) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
      ((weight_continuousOn hD.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  let F := fun t : ℝ => Real.log (1 + 2*D*t) / (2*D)
  have hDer : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt F (weight D t) t := by
    intro t ht
    rw [uIcc_of_le h0] at ht
    have hL := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD.le) ht.1
    have hV : 1 + 2 * D * t ≠ 0 := by linarith
    have hLin := ((hasDerivAt_id t).const_mul (2*D)).const_add 1
    have h := ((Real.hasDerivAt_log hV).comp t hLin).div_const (2*D)
    convert h using 1
    · rfl
    · unfold weight
      field_simp [show 2 * D ≠ 0 by positivity]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt]
  simp [F,timeBudget]

def weightENN (D : ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (weight D t)

theorem weightENN_measurable (D : ℝ) : Measurable (weightENN D) := by
  unfold weightENN weight
  fun_prop

theorem weighted_clock_mass {D : ℝ} (hD : 0 < D) :
    (∫⁻ t, weightENN D t ∂clockMeasure) = ENNReal.ofReal (timeBudget D) := by
  rw [← weight_intervalIntegral hD, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((weight_continuousOn hD.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (weight_pos hD.le (le_of_lt ht.1)).le)).symm

def weightLaw (D : ℝ) := clockMeasure.withDensity (weightENN D)

theorem weightLaw_univ {D : ℝ} (hD : 0 < D) :
    weightLaw D univ = ENNReal.ofReal (timeBudget D) := by
  rw [weightLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,weighted_clock_mass hD]

theorem weightLaw_univ_pos {D : ℝ} (hD : 0 < D) : 0 < weightLaw D univ := by
  rw [weightLaw_univ hD,ENNReal.ofReal_pos,timeBudget]
  apply div_pos
  · apply Real.log_pos
    linarith
  · positivity

theorem weightLaw_finite {D : ℝ} (hD : 0 < D) : IsFiniteMeasure (weightLaw D) :=
  ⟨by rw [weightLaw_univ hD]; exact ENNReal.ofReal_lt_top⟩

instance (D : ℝ) : NullSingletonClass (weightLaw D) :=
  ⟨fun x => withDensity_absolutelyContinuous _ _ (show clockMeasure {x} = 0 by
    unfold clockMeasure
    exact measure_singleton x)⟩

/-- The C_D from the root/fork deletion analysis multiplies, but never
changes the factorial time budget for the three segments. -/
theorem three_weighted_chain_mass {D : ℝ} (hD : 0 < D) (a b c : Nat) :
    ((Measure.pi (fun _ : Fin a => weightLaw D)).prod
      (Measure.pi (fun _ : Fin b => weightLaw D))).prod
      (Measure.pi (fun _ : Fin c => weightLaw D))
      ((PriorityClockLaw.chamber (Equiv.refl (Fin a)) ×ˢ
        PriorityClockLaw.chamber (Equiv.refl (Fin b))) ×ˢ
        PriorityClockLaw.chamber (Equiv.refl (Fin c))) =
      ENNReal.ofReal (timeBudget D) ^ (a+b+c) *
        ((a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ * (c.factorial : ℝ≥0∞)⁻¹) := by
  let : IsFiniteMeasure (weightLaw D) := weightLaw_finite hD
  simpa only [weightLaw_univ hD] using three_independent_chambers (weightLaw D)
    (weightLaw_univ_pos hD).ne' a b c

section DensityProduct

variable {A : Type*} [MeasurableSpace A]

/-- General finite heterogeneous products factor on measurable
rectangles. The equality is stated as a withDensity measure, so applies
to any clock chamber, not only rectangles. -/
theorem finite_pi_withDensity (μ : Measure A) [IsFiniteMeasure μ]
    (f : A → ℝ≥0∞) (hf : Measurable f)
    [IsFiniteMeasure (μ.withDensity f)] (n : Nat) :
    Measure.pi (fun _ : Fin n => μ.withDensity f) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity (fun x => ∏ i, f (x i)) := by
  have hgen (ν : Fin n → Measure A) [∀ i, IsFiniteMeasure (ν i)] :
      (∫⁻ x : Fin n → A, ∏ i, f (x i) ∂(Measure.pi ν)) = ∏ i, ∫⁻ y, f y ∂(ν i) := by
    -- General finite-dimensional version, inducting without identifying
    -- different coordinate measures.
    induction n with
    | zero => simp
    | succ n ih =>
      let z : Fin (n+1) := 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) z
      have hh := measurePreserving_piFinSuccAbove ν z
      let hFun := fun x : A × (Fin n → A) => f x.1 * ∏ i, f (x.2 i)
      have hMeas : Measurable hFun :=
        (hf.comp measurable_fst).mul (Finset.measurable_prod _ fun i _ =>
          hf.comp ((measurable_pi_apply i).comp measurable_snd))
      have he : (fun p : Fin (n+1) → A => ∏ i, f (p i)) = fun p => hFun (e p) := by
        funext p
        exact z.prod_univ_succAbove _
      rw [he,hh.lintegral_comp hMeas]
      change (∫⁻ w : A × (Fin n → A), f w.1 * ∏ i, f (w.2 i)
        ∂((ν z).prod (Measure.pi (fun i => ν (z.succAbove i))))) = _
      have hProd : Measurable (fun x : Fin n → A => ∏ i, f (x i)) :=
        Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))
      rw [lintegral_prod_mul hf.aemeasurable hProd.aemeasurable,
        ih, z.prod_univ_succAbove]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  have hh : (Measure.pi (fun _ : Fin n => μ)).restrict (Set.univ.pi s) =
      Measure.pi (fun i => μ.restrict (s i)) :=
    JSP960.BookSingleSurvival.ContinuousConditioning.restrict_allKeep (fun _ => μ) s
  rw [hh,hgen]
  apply Finset.prod_congr rfl
  intro i _
  exact (withDensity_apply _ (hs i)).symm

end DensityProduct

abbrev Triple (a b c : Nat) := ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin c → ℝ)

def threeRaw (a b c : Nat) : Measure (Triple a b c) :=
  ((Measure.pi (fun _ : Fin a => clockMeasure)).prod
    (Measure.pi (fun _ : Fin b => clockMeasure))).prod
    (Measure.pi (fun _ : Fin c => clockMeasure))

def threeWeight (D : ℝ) {a b c : Nat} (x : Triple a b c) : ℝ≥0∞ :=
  ((∏ i, weightENN D (x.1.1 i)) * ∏ i, weightENN D (x.1.2 i)) *
    ∏ i, weightENN D (x.2 i)

theorem threeWeight_measurable (D : ℝ) (a b c : Nat) :
    Measurable (threeWeight D (a:=a) (b:=b) (c:=c)) := by
  have hh (n : Nat) : Measurable (fun x : Fin n → ℝ => ∏ i, weightENN D (x i)) :=
    Finset.measurable_prod _ (fun i _ => (weightENN_measurable D).comp (measurable_pi_apply i))
  exact (((hh a).comp (measurable_fst.comp measurable_fst)).mul
    ((hh b).comp (measurable_snd.comp measurable_fst))).mul ((hh c).comp measurable_snd)

def threeOrders (a b c : Nat) : Set (Triple a b c) :=
  (PriorityClockLaw.chamber (Equiv.refl (Fin a)) ×ˢ
    PriorityClockLaw.chamber (Equiv.refl (Fin b))) ×ˢ
    PriorityClockLaw.chamber (Equiv.refl (Fin c))

theorem three_density_identity {D : ℝ} (hD : 0 < D) (a b c : Nat) :
    ((Measure.pi (fun _ : Fin a => weightLaw D)).prod
      (Measure.pi (fun _ : Fin b => weightLaw D))).prod
      (Measure.pi (fun _ : Fin c => weightLaw D)) =
    (threeRaw a b c).withDensity (threeWeight D) := by
  let : IsFiniteMeasure (clockMeasure.withDensity (weightENN D)) := weightLaw_finite hD
  have h₁ (n : Nat) := finite_pi_withDensity clockMeasure (weightENN D) (weightENN_measurable D) n
  have hh (n : Nat) : Measurable (fun x : Fin n → ℝ => ∏ i, weightENN D (x i)) :=
    Finset.measurable_prod _ (fun i _ => (weightENN_measurable D).comp (measurable_pi_apply i))
  simp only [weightLaw,h₁]
  rw [prod_withDensity (hh a) (hh b)]
  have hp : Measurable (fun z : (Fin a → ℝ) × (Fin b → ℝ) =>
      (∏ i, weightENN D (z.1 i)) * ∏ i, weightENN D (z.2 i)) :=
    ((hh a).comp measurable_fst).mul ((hh b).comp measurable_snd)
  rw [prod_withDensity hp (hh c)]
  rfl

/-- The entire likelihood budget is now an ordinary dominated
integral. G can be stricter than the three chambers; no independence
of selection and the failed branches is asserted. -/
theorem three_path_likelihood_bound {D : ℝ} (hD : 0 < D) (a b c : Nat)
    (G : Set (Triple a b c)) (hG : MeasurableSet G)
    (hOrd : G ⊆ threeOrders a b c) (loss : Triple a b c → ℝ≥0∞)
    (K : ℝ≥0∞) (h : ∀ x ∈ G, loss x ≤ K * threeWeight D x) :
    (∫⁻ x in G, loss x ∂threeRaw a b c) ≤
      K * (ENNReal.ofReal (timeBudget D)) ^ (a+b+c) *
        ((a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ * (c.factorial : ℝ≥0∞)⁻¹) := by
  have hl : (∫⁻ x in G, loss x ∂threeRaw a b c) ≤
      ∫⁻ x in G, K * threeWeight D x ∂threeRaw a b c :=
    lintegral_mono_ae ((ae_restrict_mem hG).mono (fun _ hx => h _ hx))
  rw [lintegral_const_mul _ (threeWeight_measurable D a b c),← withDensity_apply (threeWeight D) hG,
    ← three_density_identity hD] at hl
  have hm := measure_mono (μ := (((Measure.pi (fun _ : Fin a => weightLaw D)).prod
    (Measure.pi (fun _ : Fin b => weightLaw D))).prod
    (Measure.pi (fun _ : Fin c => weightLaw D)))) hOrd
  rw [threeOrders,three_weighted_chain_mass hD] at hm
  exact hl.trans (by rw [mul_assoc]; exact mul_le_mul_right hm _)

end
end JSP960.BookSingleSurvival.OffPathTiming

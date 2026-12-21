module

public import Response.SATGraph.CrossEntropy
public import SATReverseActualFiniteWordLimit
public import SATEnergyRedrawLocal
public import SATEnergyPartialProjection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Two one-sided estimates for passing the finite report bill to
the countable limit. The errors never involve the size of the ambient
alphabet. A star retains the finite head unchanged and charges the
remaining words separately; the pair needs only its missing mass. -/
noncomputable section
open Real Finset Response.SATGraph
namespace Response.SATModel.ReverseReport

theorem log_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with hx|hx
  · simpa [← hx] using hy.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',mul_sub x (_ / _),mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem low_cash {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    cash a + b * (1 + log r) - r ≤ cash (a+b) := by
  have hx {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) : cash x ≤ x * log y := by
    rcases x0.eq_or_lt with h|h
    · simp [cash,← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h xy) h.le
  have h₁ := hx ha (le_add_of_nonneg_right hb)
  have h₂ := hx hb (le_add_of_nonneg_left ha)
  unfold cash at *
  linarith only [h₁,h₂,log_support hb hr]

theorem high_cash {I : Type*} {s : Finset I} {a b r : ℝ} {m x : I → ℝ}
    (ha : 0 ≤ a) (hm : ∀ i ∈ s, 0 ≤ m i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm1 : ∑ i ∈ s, m i ≤ 1) (hb : ∑ i ∈ s, m i * x i = b) (hr : 0 < r) :
    cash (a+b) ≤ cash a + a * log (1+r) + b * log ((1+r)/r)
      + ∑ i ∈ s, m i * cash (x i) := by
  have h0 : 0 ≤ b := hb ▸ sum_nonneg (fun i hi => mul_nonneg (hm i hi) (hx i hi))
  have hc := add_nonneg ha h0
  rcases hc.eq_or_lt with h|h
  · have hz : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have ht : ∀ i ∈ s, m i * cash (x i) = 0 := by
      intro i hi
      have hm0 := single_le_sum (f:=fun i => m i * x i)
        (fun i hi => mul_nonneg (hm i hi) (hx i hi)) hi
      have he : m i * x i = 0 := le_antisymm (hm0.trans_eq (hb.trans hb0))
        (mul_nonneg (hm i hi) (hx i hi))
      rw [cash,← mul_assoc,he,zero_mul]
    rw [sum_eq_zero ht]
    simp [hz,hb0,cash]
  let y := (a+b) / ((1+r)/r)
  have hy : 0 < y := by unfold y; positivity
  have hz : (a+b)/(1+r) + y = a+b := by
    unfold y
    field_simp
  have h₁ : a * log (a+b) ≤ cash a + a * log (1+r) + ((a+b)/(1+r)-a) := by
    have hs := log_support ha (div_pos h (by positivity : 0 < 1+r))
    rw [log_div h.ne' (by positivity)] at hs
    unfold cash
    linarith only [hs]
  have h₂ : b * log (a+b) ≤ (∑ i ∈ s, m i * cash (x i)) + b * log ((1+r)/r) + (y-b) := by
    have hs := sum_le_sum (s:=s) (fun i hi =>
      mul_le_mul_of_nonneg_left (log_support (hx i hi) hy) (hm i hi))
    simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,hb] at hs
    have hlog : log y = log (a+b) - log ((1+r)/r) := log_div h.ne' (by positivity)
    rw [hlog] at hs
    simp only [cash,← mul_assoc]
    linarith only [hs,mul_le_of_le_one_left hy.le hm1]
  rw [cash,add_mul]
  linarith only [h₁,h₂,hz]

#print axioms high_cash
#print axioms low_cash
end Response.SATModel.ReverseReport
end

/-! Pass costs of finitely many retained words jointly. The two-slot
pairing term is the case W = set of retained labels, with equal tags in
both positions; the star uses full words as labels. -/
noncomputable section
open scoped Classical Topology NNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {J W D I : Type*} [Countable J] [Fintype W] [Fintype D]

def headCharge (B : ℝ≥0) (tags : W→D→J) :
    C(WeightedWordInput W D J,ℝ) :=
  ⟨fun z => cash (∑ w, (weightedWordLikelihood B tags z w : ℝ)),
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun w _ => by
      change Continuous ((fun r : ℝ≥0 => (r : ℝ)) ∘
        (fun z : WeightedWordInput W D J => weightedWordLikelihood B tags z w))
      have hw : Continuous (fun z : WeightedWordInput W D J => weightedWordLikelihood B tags z w) :=
        (continuous_apply w).comp (weightedWordLikelihood_continuous B tags)
      exact NNReal.continuous_coe.comp hw)⟩

theorem head_charge_limit (F : Filter I)
    (B : ℝ≥0) (tags : W→D→J)
    (a : I→(W→unitInterval)) (a₀ : W→unitInterval) (ha : Tendsto a F (𝓝 a₀))
    (Γ : I→D→ProbabilityMeasure (CompactPosterior J)) (Γ₀ : D→ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ d,Tendsto (fun i=>Γ i d) F (𝓝 (Γ₀ d))) :
    Tendsto (fun i=>∫ q,headCharge B tags (a i,q)
      ∂(ProbabilityMeasure.pi (Γ i) : Measure _)) F
      (𝓝 (∫ q,headCharge B tags (a₀,q) ∂(ProbabilityMeasure.pi Γ₀ : Measure _))) := by
  let H := headCharge B tags
  have hPi : Tendsto (fun i=>ProbabilityMeasure.pi (Γ i)) F (𝓝 (ProbabilityMeasure.pi Γ₀)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.2 hΓ)
  have hDir := continuous_diracProba.continuousAt.tendsto.comp ha
  have hMix : Tendsto (fun i=>(diracProba (a i)).prod (ProbabilityMeasure.pi (Γ i))) F
      (𝓝 ((diracProba a₀).prod (ProbabilityMeasure.pi Γ₀))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hPi)
  have hOut := (ProbabilityMeasure.continuous_integral_of_compactSpace H).continuousAt.tendsto.comp hMix
  have hEval (c : W→unitInterval) (G : D→ProbabilityMeasure (CompactPosterior J)) :
      (∫ z,H z ∂((diracProba c).prod (ProbabilityMeasure.pi G) : Measure _)) =
      ∫ y,H (c,y) ∂(ProbabilityMeasure.pi G : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change (∫ z,H z ∂(Measure.dirac c).prod (ProbabilityMeasure.pi G : Measure _))=_
    have hi : Integrable H ((Measure.dirac c).prod (ProbabilityMeasure.pi G : Measure _)) :=
      H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hi,integral_dirac]
  simpa only [Function.comp_def,hEval,H] using hOut



#print axioms head_charge_limit
end Response.SATModel.ReverseReport
end

/-! Truncation costs at a fixed physical type. The retained likelihood
is never renormalized. In particular the comparison is meaningful for
the empty head as well. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K : Type} [Fintype X] [Fintype A] [Fintype K]
    (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool)

def likelihoodAt (x : X) (q : K → SimplexRow A) : ℝ :=
  ∏ k, (q k).val (w k x) / p.w (w k x)

def wordTax (x : X) : ℝ := ∑ k, -Real.log (p.w (w k x))

def inputLaw := Measure.pi (fun k => (v (c k) : Measure (SimplexRow A)))

omit [Fintype X] in
theorem likelihoodAt_nonneg (x : X) (q : K → SimplexRow A) :
    0 ≤ likelihoodAt p w x q :=
  prod_nonneg (fun k _ => div_nonneg ((q k).property.1 _) (p.nonneg _))

omit [Fintype X] in
theorem likelihoodAt_continuous (x : X) : Continuous (likelihoodAt p w x) :=
  continuous_finsetProd _ fun k _ =>
    ((SimplexRow.continuous_at _).comp (continuous_apply k)).div_const _

omit [Fintype X] in
theorem likelihoodAt_one (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i) (x : X) :
    (∫ q, likelihoodAt p w x q ∂inputLaw v c) = 1 := by
  unfold likelihoodAt inputLaw
  rw [integral_fintype_prod_eq_prod (fun k (q : SimplexRow A) => q.val (w k x) / p.w (w k x))]
  exact prod_eq_one fun k _ => by rw [integral_div,h,div_self (hp _).ne']

omit [Fintype X] in
theorem likelihoodAt_tax (hp : ∀ i, 0 < p.w i) (x : X) (q : K → SimplexRow A) :
    cash (likelihoodAt p w x q) ≤ likelihoodAt p w x q * wordTax p w x := by
  rcases (likelihoodAt_nonneg p w x q).eq_or_lt with h|h
  · simp [cash,← h]
  apply mul_le_mul_of_nonneg_left _ h.le
  have hh : likelihoodAt p w x q ≤ ∏ k, (p.w (w k x))⁻¹ := by
    refine prod_le_prod₀ (fun k _ => div_nonneg ((q k).property.1 _) (p.nonneg _)) ?_
    intro k _
    have hq : (q k).val (w k x) ≤ 1 :=
      (single_le_sum (fun a _ => (q k).property.1 a) (mem_univ _)).trans_eq (q k).property.2
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (p.nonneg _)) hq
  refine (Real.log_le_log h hh).trans_eq ?_
  rw [Real.log_prod (fun i _ => inv_ne_zero (hp _).ne')]
  simp only [Real.log_inv,wordTax]

def headZ (s : Finset X) (q : K → SimplexRow A) :=
  ∑ x ∈ s, μ.w x * likelihoodAt p w x q

theorem headZ_continuous (s : Finset X) : Continuous (headZ p μ w s) :=
  continuous_finsetSum _ (fun x _ => continuous_const.mul (likelihoodAt_continuous p w x))

theorem headZ_nonneg (s : Finset X) (q : K → SimplexRow A) :
    0 ≤ headZ p μ w s q :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (likelihoodAt_nonneg p w i q)

theorem headZ_split (s : Finset X) (q : K → SimplexRow A) :
    headZ p μ w s q + headZ p μ w sᶜ q = localZ p μ w q := sum_add_sum_compl s _

theorem cut_cost_pointwise (hp : ∀ i, 0 < p.w i) (s : Finset X)
    {r : ℝ} (hr : 0 < r) (q : K → SimplexRow A) :
    cash (localZ p μ w q) ≤ cash (headZ p μ w s q) +
      localZ p μ w q * Real.log (1+r) +
      ∑ i ∈ sᶜ, μ.w i * likelihoodAt p w i q * (Real.log ((1+r)/r) + wordTax p w i) := by
  have hm : ∑ i ∈ sᶜ, μ.w i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => μ.nonneg i)).trans_eq μ.total
  have hh := high_cash (x:=fun i => likelihoodAt p w i q) (headZ_nonneg p μ w s q)
    (fun i _ => μ.nonneg i) (fun i _ => likelihoodAt_nonneg p w i q) hm
    (rfl : _ = headZ p μ w sᶜ q) hr
  rw [← headZ_split p μ w s q]
  refine hh.trans ?_
  rw [add_assoc,add_assoc]
  have hl := mul_nonneg (headZ_nonneg p μ w sᶜ q)
    (Real.log_nonneg (by linarith : 1 ≤ 1+r))
  have ht := sum_le_sum (s:=sᶜ) (fun i _ =>
    mul_le_mul_of_nonneg_left (likelihoodAt_tax p w hp i q) (μ.nonneg i))
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at ht ⊢
  unfold headZ
  unfold headZ at hl
  linarith only [hl,ht]

#print axioms cut_cost_pointwise
end Response.SATModel.ReverseReport
end

/-! Integrate the two one-sided truncation estimates against a product
of arbitrary barycentric incoming report measures. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K : Type} [Fintype X] [Fintype A] [Fintype K]
    (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool)

instance input_probability : IsProbabilityMeasure (inputLaw v c) := by
  unfold inputLaw
  infer_instance

private theorem integ {f : (K → SimplexRow A) → ℝ}
    (h : Continuous f) : Integrable f (inputLaw v c) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def headPrice (s : Finset X) :=
  ∫ q, cash (headZ p μ w s q) ∂inputLaw v c

def fullPrice :=
  ∫ q, cash (localZ p μ w q) ∂inputLaw v c

theorem tail_integral (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i)
    (s : Finset X) (g : X → ℝ) :
    (∫ q, ∑ x ∈ s, μ.w x * likelihoodAt p w x q * g x ∂inputLaw v c)
       = ∑ x ∈ s, μ.w x * g x := by
  have hI : ∀ x ∈ s, Integrable (fun q => μ.w x * likelihoodAt p w x q * g x) (inputLaw v c) :=
    fun x _ => integ v c ((continuous_const.mul (likelihoodAt_continuous p w x)).mul continuous_const)
  rw [integral_finsetSum _ hI]
  exact sum_congr rfl fun x _ => by
    rw [integral_mul_const,integral_const_mul,likelihoodAt_one p w v c h hp,mul_one]

theorem full_price_upper (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i)
    (s : Finset X) {r : ℝ} (hr : 0 < r) :
    fullPrice p μ w v c ≤ headPrice p μ w v c s + Real.log (1+r) +
      ∑ i ∈ sᶜ, μ.w i * (Real.log ((1+r)/r) + wordTax p w i) := by
  let g (x : X) := Real.log ((1+r)/r) + wordTax p w x
  have h₀ : Integrable (fun q => cash (localZ p μ w q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (localZ_continuous p μ w))
  have h₁ : Integrable (fun q => cash (headZ p μ w s q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (headZ_continuous p μ w s))
  have h₂ : Integrable (fun q => localZ p μ w q * Real.log (1+r)) (inputLaw v c) :=
    integ v c ((localZ_continuous p μ w).mul continuous_const)
  have h₃ : Integrable (fun q => ∑ i ∈ sᶜ, μ.w i * likelihoodAt p w i q * g i) (inputLaw v c) :=
    integ v c (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (likelihoodAt_continuous p w i)).mul continuous_const)
  refine (integral_mono h₀ ((h₁.add h₂).add h₃) (cut_cost_pointwise p μ w hp s hr)).trans_eq ?_
  have hu : (∫ q, localZ p μ w q ∂inputLaw v c) = 1 := localZ_one p μ w v h hp c
  erw [integral_add (h₁.add h₂) h₃,integral_add h₁ h₂,integral_mul_const,hu,one_mul,
    tail_integral p μ w v c h hp sᶜ g]
  rfl

theorem full_price_lower (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i)
    (s : Finset X) {r : ℝ} (hr : 0 < r) :
    headPrice p μ w v c s + (∑ i ∈ sᶜ, μ.w i * (1+Real.log r)) - r ≤
      fullPrice p μ w v c := by
  have h₀ : Integrable (fun q => cash (localZ p μ w q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (localZ_continuous p μ w))
  have h₁ : Integrable (fun q => cash (headZ p μ w s q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (headZ_continuous p μ w s))
  have h₂ : Integrable (fun q => headZ p μ w sᶜ q * (1+Real.log r)) (inputLaw v c) :=
    integ v c ((headZ_continuous p μ w sᶜ).mul continuous_const)
  have ht : (∫ q, headZ p μ w sᶜ q * (1+Real.log r) ∂inputLaw v c) =
      ∑ i ∈ sᶜ, μ.w i * (1+Real.log r) := by
    simp only [headZ,sum_mul]
    exact tail_integral p μ w v c h hp sᶜ (fun _=>1+Real.log r)
  refine le_trans ?_ (integral_mono ((h₁.add h₂).sub (integrable_const r)) h₀ ?_)
  · erw [integral_sub (h₁.add h₂) (integrable_const r),integral_add h₁ h₂,ht,
      integral_const,probReal_univ,one_smul]
    exact le_rfl
  · intro q
    change cash (headZ p μ w s q) + headZ p μ w sᶜ q * (1+Real.log r) - r ≤ cash (localZ p μ w q)
    rw [← headZ_split p μ w s q]
    exact low_cash (headZ_nonneg _ _ _ _ _) (headZ_nonneg _ _ _ _ _) hr

#print axioms full_price_upper
#print axioms full_price_lower
end Response.SATModel.ReverseReport
end

/-! A finite head is indexed by *words*, not by their (possibly repeated)
owners. Every retained occurrence contributes to the coefficient.
The gate below works for stars and for the two matched edge reports. -/
noncomputable section
open scoped Classical Topology NNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K J W : Type} [Fintype X] [Fintype A] [Fintype K] [Fintype W]
    [Countable J] (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool) (f : A → Option J)

omit [Countable J] in
theorem kept_coordinate {a : A} {j : J}
    (h : ∀ b : A, f b = some j ↔ b = a) (q : SimplexRow A) :
    (compactPosteriorCoeff j (cutRow f q) : ℝ) = q.val a := by
  change ((fibreWeight f q.val (some j)).toNNReal : ℝ) = _
  rw [Real.coe_toNNReal _ (show 0 ≤ fibreWeight f q.val (some j) from
    sum_nonneg (fun a _ => q.property.1 a))]
  simp only [fibreWeight,sum_filter,h,sum_ite_eq',mem_univ,ite_true]

theorem cut_pi :
    (inputLaw v c).map (fun q k => cutRow f (q k)) =
      (ProbabilityMeasure.pi (fun k => cutLaw f (v (c k))) : Measure _) := by
  let ν := fun k => (v (c k) : Measure (SimplexRow A))
  let g := fun _ : K => cutRow f
  have h (k : K) : AEMeasurable (g k) (ν k) := (cutRow_continuous f).measurable.aemeasurable
  let _ (k : K) : IsProbabilityMeasure ((ν k).map (g k)) :=
    (Measure.isProbabilityMeasure_map_iff (h k)).2 inferInstance
  exact Measure.pi_map_pi (μ:=ν) (f:=g) h

variable (B : ℝ≥0) (tags : W → K → J) (a : W → unitInterval)
    (mark : X → Option W)

def chargedSet := univ.filter (fun x => ∃ t, mark x = some t)

variable (hs : ∀ x t, mark x = some t →
        ∀ k b, f b = some (tags t k) ↔ b = w k x)
    (ha : ∀ t, ∑ x ∈ univ.filter (fun x => mark x = some t),
      μ.w x / (∏ k, p.w (w k x)) = (B : ℝ) * (a t : ℝ))

include hs ha
omit [Countable J] in
theorem kept_pointwise (q : K → SimplexRow A) :
    cash (headZ p μ w (chargedSet mark) q) =
      headCharge B tags (a, fun k => cutRow f (q k)) := by
  change cash _ = cash (∑ t, (weightedWordLikelihood B tags (a,fun k => cutRow f (q k)) t : ℝ))
  apply congrArg cash
  have h₁ (t : W) :
      (weightedWordLikelihood B tags (a,fun k => cutRow f (q k)) t : ℝ) =
      ∑ x ∈ univ.filter (fun x => mark x = some t), μ.w x * likelihoodAt p w x q := by
    simp only [weightedWordLikelihood, NNReal.coe_mul, NNReal.coe_prod,
      Real.coe_toNNReal _ (a t).property.1, ← ha, sum_mul]
    apply sum_congr rfl
    intro x hx
    simp_rw [fun k => kept_coordinate f (hs x t (mem_filter.mp hx).2 k) (q k)]
    rw [likelihoodAt,prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]
  simp_rw [h₁]
  simp only [chargedSet,headZ,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  cases h : mark x <;> simp

theorem kept_test :
    headPrice p μ w v c (chargedSet mark) =
    ∫ q, headCharge B tags (a,q) ∂(ProbabilityMeasure.pi (fun k => cutLaw f (v (c k))) : Measure _) := by
  have hm : Measurable (fun (q : K → SimplexRow A) k => cutRow f (q k)) :=
    Measurable.of_eval fun k => (cutRow_continuous f).measurable.comp (measurable_pi_apply k)
  have hc : Continuous (fun q => headCharge B tags (a,q)) :=
    (headCharge B tags).continuous.comp (continuous_const.prodMk continuous_id)
  rw [← cut_pi v c f,integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (kept_pointwise p μ w f B tags a mark hs ha))

#print axioms kept_test
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical Topology NNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {J W K I : Type*} [Countable J] [Fintype W] [Fintype K]

def finiteCost (tags : W → K → J) (a : W → ℝ)
    (Γ : K → ProbabilityMeasure (CompactPosterior J)) : ℝ :=
  ∫ q : K → CompactPosterior J, cash (∑ w, a w * ∏ k, (compactPosteriorCoeff (tags w k) (q k) : ℝ))
    ∂(ProbabilityMeasure.pi Γ : Measure _)

def clip (b : ℝ) (a : W → ℝ) (w : W) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (a w / b)

omit [Fintype W] in
theorem clip_tendsto (F : Filter I) (b : ℝ) (a : I → W → ℝ) (a₀ : W → ℝ)
    (ha : ∀ w, Tendsto (fun i => a i w) F (𝓝 (a₀ w))) :
    Tendsto (fun i => clip b (a i)) F (𝓝 (clip b a₀)) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  exact (show Continuous (Set.projIcc (0:ℝ) 1 zero_le_one)
    from continuous_projIcc).continuousAt.tendsto.comp ((ha w).div_const b)

omit [Fintype W] in
theorem clip_mul {b : ℝ} (hb : 0 < b) (a : W → ℝ) (w : W)
    (ha : 0 ≤ a w ∧ a w ≤ b) : b * (clip b a w : ℝ) = a w := by
  have h : a w / b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hb.le,(div_le_one hb).mpr ha.2⟩
  unfold clip
  rw [Set.projIcc_of_mem _ h]
  exact mul_div_cancel₀ _ hb.ne'

omit [Countable J] in
theorem clip_cost (tags : W → K → J) {b : ℝ} (hb : 0 < b) (a : W → ℝ)
    (ha : ∀ w, 0 ≤ a w ∧ a w ≤ b) (Γ : K → ProbabilityMeasure (CompactPosterior J)) :
    (∫ q, headCharge ⟨b,hb.le⟩ tags (clip b a,q) ∂(ProbabilityMeasure.pi Γ : Measure _)) =
      finiteCost tags a Γ := by
  unfold finiteCost
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change cash (∑ w, (weightedWordLikelihood ⟨b,hb.le⟩ tags (clip b a,q) w : ℝ)) = _
  refine congrArg cash (sum_congr rfl (fun w _ => ?_))
  unfold weightedWordLikelihood
  rw [NNReal.coe_mul,NNReal.coe_prod]
  change b * (Real.toNNReal (clip b a w : ℝ) : ℝ) * _ = _
  rw [Real.coe_toNNReal _ (clip b a w).property.1,clip_mul hb a w (ha w)]

theorem finiteCost_limit (F : Filter I) (tags : W → K → J)
    (a : I → W → ℝ) (a₀ : W → ℝ)
    (ha : ∀ w, Tendsto (fun i => a i w) F (𝓝 (a₀ w)))
    (ha₀ : ∀ w, 0 ≤ a₀ w) (han : ∀ᶠ i in F, ∀ w, 0 ≤ a i w)
    (Γ : I → K → ProbabilityMeasure (CompactPosterior J))
    (Γ₀ : K → ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ k,Tendsto (fun i => Γ i k) F (𝓝 (Γ₀ k))) :
    Tendsto (fun i => finiteCost tags (a i) (Γ i)) F (𝓝 (finiteCost tags a₀ Γ₀)) := by
  let b := (∑ w, a₀ w) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sum_nonneg fun w _ => ha₀ w) one_pos
  have ht (w : W) : a₀ w < b :=
    (single_le_sum (fun i _ => ha₀ i) (mem_univ w)).trans_lt (lt_add_one _)
  have hc := head_charge_limit F ⟨b,hb.le⟩ tags _ _ (clip_tendsto F b a a₀ ha) Γ Γ₀ hΓ
  rw [clip_cost tags hb _ (fun w => ⟨ha₀ w,(ht w).le⟩)] at hc
  refine hc.congr' ?_
  have he : ∀ᶠ i in F, ∀ w, a i w ≤ b :=
    eventually_all.mpr (fun w => (ha w).eventually (ge_mem_nhds (ht w)))
  filter_upwards [han,he] with i h₁ h₂
  exact clip_cost tags hb _ (fun w => ⟨h₁ w,h₂ w⟩) _

#print axioms finiteCost_limit
end Response.SATModel.ReverseReport
end

/-! Work with savings rather than charges.  Mixing can only increase
the amount saved relative to the sum of the one-letter tax caps. -/
noncomputable section
open Real Finset Response.SATGraph
namespace Response.SATModel.ReverseReport

theorem cash_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (1 + log y) ≤ cash x + y := by
  unfold cash
  linarith only [log_support hx hy]

theorem cash_split {I : Type*} (s : Finset I) (a b : ℝ) (m f : I → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hM : b + ∑ i ∈ s, m i = 1) :
    cash (a + ∑ i ∈ s, m i * f i) ≤
      (cash a - a * log b) + ∑ i ∈ s, m i * cash (f i) := by
  let z := a + ∑ i ∈ s, m i * f i
  have hz : 0 ≤ z := add_nonneg ha (sum_nonneg (fun i hi => mul_nonneg (hm i hi) (hf i hi)))
  rcases hz.eq_or_lt with hz|hz
  · have ha0 : a = 0 := le_antisymm (by
      refine (le_add_of_nonneg_right ?_).trans_eq hz.symm
      exact sum_nonneg fun i hi => mul_nonneg (hm i hi) (hf i hi)) ha
    have hs : ∑ i ∈ s, m i * cash (f i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have h : m i * f i ≤ z :=
        (single_le_sum (fun j hj => mul_nonneg (hm j hj) (hf j hj)) hi).trans
          (le_add_of_nonneg_left ha)
      have h0 := le_antisymm (h.trans_eq hz.symm) (mul_nonneg (hm i hi) (hf i hi))
      rw [cash,← mul_assoc,h0,zero_mul]
    change cash z ≤ _
    rw [hs]
    simp [hz.symm,ha0,cash]
  have h₀ : a * (1 + log z) ≤ cash a - a * log b + b * z := by
    rcases hb.eq_or_lt with hb|hb
    · simp [hab hb.symm,hb.symm,cash]
    have h := cash_support ha (mul_pos hb hz)
    rw [log_mul hb.ne' hz.ne'] at h
    linarith
  have ht : (∑ i ∈ s, m i * f i) * (1 + log z) ≤
      (∑ i ∈ s, m i * cash (f i)) + (∑ i ∈ s, m i) * z := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left (cash_support (hf i hi) hz) (hm i hi)
  have hh := add_le_add h₀ ht
  rw [←add_mul,add_add_add_comm,←add_mul,hM,one_mul] at hh
  change z * (1+log z) ≤ _ at hh
  change z * log z ≤ _
  linarith only [hh]

#print axioms cash_split
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K : Type} [Fintype X] [Fintype A] [Fintype K]
    (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool)

theorem cut_saving_point (hp : ∀ i, 0 < p.w i) (s : Finset X) (q : K → SimplexRow A) :
    cash (localZ p μ w q) ≤ cash (headZ p μ w s q) -
      headZ p μ w s q * Real.log (∑ i ∈ s, μ.w i) +
      ∑ i ∈ sᶜ, μ.w i * likelihoodAt p w i q * wordTax p w i := by
  have h0 : ∑ i ∈ s, μ.w i = 0 → headZ p μ w s q = 0 := by
    intro hc
    exact sum_eq_zero fun i hi => by
      rw [(sum_eq_zero_iff_of_nonneg (fun i _ => μ.nonneg i)).mp hc i hi,zero_mul]
  have h := cash_split sᶜ (headZ p μ w s q) (∑ i ∈ s, μ.w i) μ.w
    (fun i => likelihoodAt p w i q) (headZ_nonneg p μ w s q) (sum_nonneg (fun i _ => μ.nonneg i))
    h0 (fun i _ => μ.nonneg i) (fun i _ => likelihoodAt_nonneg p w i q)
    ((sum_add_sum_compl s _).trans μ.total)
  rw [←headZ_split p μ w s q]
  refine h.trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (likelihoodAt_tax p w hp i q) (μ.nonneg i)

theorem cut_saving (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i) (s : Finset X) :
    (∑ i ∈ s, μ.w i * wordTax p w i) - headPrice p μ w v c s + cash (∑ i ∈ s, μ.w i) ≤
      (∑ i, μ.w i * wordTax p w i) - fullPrice p μ w v c := by
  let l := Real.log (∑ i ∈ s, μ.w i)
  have h₀ : Integrable (fun q => cash (localZ p μ w q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (localZ_continuous p μ w))
  have h₁ : Integrable (fun q => cash (headZ p μ w s q)) (inputLaw v c) :=
    integ v c (Real.continuous_mul_log.comp (headZ_continuous p μ w s))
  have h₂ : Integrable (fun q => headZ p μ w s q * l) (inputLaw v c) :=
    integ v c ((headZ_continuous p μ w s).mul continuous_const)
  have h₃ : Integrable (fun q => ∑ i ∈ sᶜ, μ.w i * likelihoodAt p w i q * wordTax p w i)
      (inputLaw v c) :=
    integ v c (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (likelihoodAt_continuous p w i)).mul continuous_const)
  have hc : (∫ q, headZ p μ w s q * l ∂inputLaw v c) = cash (∑ i ∈ s, μ.w i) := by
    simpa only [headZ,←sum_mul,cash,l] using tail_integral p μ w v c h hp s (fun _ => l)
  have hh := integral_mono h₀ ((h₁.sub h₂).add h₃) (cut_saving_point p μ w hp s)
  erw [integral_add (h₁.sub h₂) h₃,integral_sub h₁ h₂,hc,
    tail_integral p μ w v c h hp sᶜ (wordTax p w)] at hh
  unfold headPrice fullPrice
  rw [←sum_add_sum_compl s (fun i => μ.w i * wordTax p w i)]
  linarith only [hh]

#print axioms cut_saving
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical Topology NNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {J W K I : Type} [Countable J] [Fintype W] [Fintype K]

def finiteSaving (tags : W → K → J) (a : W → ℝ) (p : J → ℝ)
    (Γ : K → ProbabilityMeasure (CompactPosterior J)) : ℝ :=
  (∑ w, a w * ∑ k, -Real.log (p (tags w k))) -
    finiteCost tags (fun w => a w / ∏ k, p (tags w k)) Γ + cash (∑ w, a w)

theorem finiteSaving_limit (F : Filter I) (tags : W → K → J)
    (a : I → W → ℝ) (a₀ : W → ℝ)
    (ha : ∀ w, Tendsto (fun i => a i w) F (𝓝 (a₀ w)))
    (ha₀ : ∀ w, 0 ≤ a₀ w) (han : ∀ᶠ i in F, ∀ w, 0 ≤ a i w)
    (p : I → J → ℝ) (p₀ : J → ℝ)
    (hp : ∀ j, Tendsto (fun i => p i j) F (𝓝 (p₀ j)))
    (hp₀ : ∀ w k, 0 < p₀ (tags w k))
    (Γ : I → K → ProbabilityMeasure (CompactPosterior J))
    (Γ₀ : K → ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ k,Tendsto (fun i => Γ i k) F (𝓝 (Γ₀ k))) :
    Tendsto (fun i => finiteSaving tags (a i) (p i) (Γ i)) F
      (𝓝 (finiteSaving tags a₀ p₀ Γ₀)) := by
  have he : ∀ᶠ i in F, ∀ w k, 0 < p i (tags w k) :=
    eventually_all.mpr (fun w => eventually_all.mpr
      (fun k => (hp _).eventually (lt_mem_nhds (hp₀ w k))))
  have hc := finiteCost_limit F tags (fun i w => a i w / ∏ k, p i (tags w k))
    (fun w => a₀ w / ∏ k, p₀ (tags w k))
    (fun w => (ha w).div (tendsto_finsetProd _ fun k _ => hp _)
      (prod_pos (fun k _ => hp₀ w k)).ne')
    (fun w => div_nonneg (ha₀ w) (prod_nonneg (fun k _ => (hp₀ w k).le)))
    ((han.and he).mono (fun i h w => div_nonneg (h.1 w) (prod_nonneg (fun k _ => (h.2 w k).le))))
    Γ Γ₀ hΓ
  exact ((tendsto_finsetSum _ (fun w _ => (ha w).mul
    (tendsto_finsetSum _ fun k _ => ((hp _).log (hp₀ w k).ne').neg))).sub hc).add
    (Real.continuous_mul_log.continuousAt.tendsto.comp (tendsto_finsetSum _ fun w _ => ha w))

theorem scale_cash (x y : ℝ) : cash (x*y) = x * cash y + cash x * y := by
  by_cases hx : x = 0
  · simp [hx,cash]
  by_cases hy : y = 0
  · simp [hy,cash]
  unfold cash
  rw [Real.log_mul hx hy]
  ring

#print axioms finiteSaving_limit
end Response.SATModel.ReverseReport
end

/-! Incidence counts of a finite family of words suffice. A retained
word that has no representatives in the table contributes nothing. -/
noncomputable section
open scoped Classical Topology NNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K J W : Type} [Fintype X] [Fintype A] [Fintype K] [Fintype W]
    [Countable J] (p : Probe.Law A) (μ : Probe.Law X) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool) (f : A → Option J) (tags : W → K → J)
    (mark : X → Option W) (r : ℝ) (a : W → ℝ) (π : J → ℝ)

variable (hs : ∀ x t, mark x = some t →
        ∀ k b, f b = some (tags t k) ↔ b = w k x)
    (ht : ∀ x t, mark x = some t → ∀ k, p.w (w k x) = π (tags t k))
    (ha : ∀ t, r * (∑ x ∈ univ.filter (fun x => mark x = some t), μ.w x) = a t)

omit [Countable J] in
theorem by_mark (g : X → ℝ) (h : W → ℝ)
    (hg : ∀ x t, mark x = some t → g x = h t) (ha : ∀ t,
      r * (∑ x ∈ univ.filter (fun x => mark x = some t), μ.w x) = a t) :
    r * (∑ x ∈ chargedSet mark, μ.w x * g x) = ∑ t, a t * h t := by
  simp_rw [← ha,mul_assoc,sum_mul]
  rw [←mul_sum]
  refine congrArg (r * ·) ?_
  simp only [chargedSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  cases h₀ : mark x with
  | none => simp
  | some t => simp [hg x t h₀]

include hs ht ha
omit [Countable J] in
theorem partial_cash (q : K → SimplexRow A) :
    cash (∑ t, (a t / ∏ k, π (tags t k)) *
      ∏ k, (compactPosteriorCoeff (tags t k) (cutRow f (q k)) : ℝ)) =
    cash (r * headZ p μ w (chargedSet mark) q) := by
  refine congrArg cash ?_
  have hz := by_mark μ mark r a (fun x => likelihoodAt p w x q)
    (fun t => ∏ k, (compactPosteriorCoeff (tags t k) (cutRow f (q k)) : ℝ) / π (tags t k))
    (fun x t h => prod_congr rfl fun k _ => by rw [kept_coordinate f (hs x t h k),ht x t h k]) ha
  apply Eq.trans _ hz.symm
  exact sum_congr rfl fun t _ => by rw [prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]

theorem partial_fee (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i) :
    finiteCost tags (fun t => a t / ∏ k, π (tags t k)) (fun k => cutLaw f (v (c k))) =
      r * headPrice p μ w v c (chargedSet mark) + cash r * (∑ i ∈ chargedSet mark, μ.w i) := by
  let z := headZ p μ w (chargedSet mark)
  let L := inputLaw v c
  have hi : Integrable z L :=
    (headZ_continuous p μ w _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun q => cash (z q)) L :=
    (Real.continuous_mul_log.comp (headZ_continuous p μ w _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : (∫ q, z q ∂L) = ∑ i ∈ chargedSet mark, μ.w i := by
    simpa only [z,L,headZ,mul_one] using tail_integral p μ w v c h hp (chargedSet mark) (fun _ => 1)
  have hm : Measurable (fun (q : K → SimplexRow A) k => cutRow f (q k)) :=
    Measurable.of_eval fun k => (cutRow_continuous f).measurable.comp (measurable_pi_apply k)
  have hc : Continuous (fun q : K → CompactPosterior J =>
      cash (∑ t, (a t / ∏ k, π (tags t k)) * ∏ k,
        (compactPosteriorCoeff (tags t k) (q k) : ℝ))) :=
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun t _ =>
      continuous_const.mul (continuous_finsetProd _ fun k _ => by
        change Continuous ((fun r : ℝ≥0 => (r : ℝ)) ∘
          (fun q : K → CompactPosterior J => compactPosteriorCoeff (tags t k) (q k)))
        have hk : Continuous
            (fun q : K → CompactPosterior J => compactPosteriorCoeff (tags t k) (q k)) :=
          (compactPosteriorCoeff (tags t k)).continuous.comp (continuous_apply k)
        exact NNReal.continuous_coe.comp hk))
  rw [finiteCost,← cut_pi v c f,integral_map hm.aemeasurable hc.aestronglyMeasurable]
  refine Eq.trans (b := ∫ q, r * cash (z q) + cash r * z q ∂L) ?_ ?_
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact (partial_cash p μ w f tags mark r a π hs ht ha q).trans (scale_cash _ _)
  rw [integral_add (hi'.const_mul r) (hi.const_mul (cash r)), integral_const_mul,integral_const_mul,hz]
  rfl

theorem save_any_head (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i) (hr : 0 ≤ r) :
    finiteSaving tags a π (fun k => cutLaw f (v (c k))) ≤
      r * ((∑ i, μ.w i * wordTax p w i) - fullPrice p μ w v c) := by
  have h₁ : r * (∑ x ∈ chargedSet mark, μ.w x) = ∑ t, a t := by
    simpa only [mul_one] using by_mark μ mark r a (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) ha
  have h₂ := by_mark μ mark r a (wordTax p w) (fun t => ∑ k, -Real.log (π (tags t k)))
    (fun x t hx => sum_congr rfl fun k _ => by rw [ht x t hx k]) ha
  rw [finiteSaving,←h₁,←h₂,partial_fee p μ w v c f tags mark r a π hs ht ha h hp,scale_cash]
  linarith only [mul_le_mul_of_nonneg_left (cut_saving p μ w v c h hp (chargedSet mark)) hr]

#print axioms save_any_head
end Response.SATModel.ReverseReport
end

/-! Positive series on the incoming reports. We work with unnormalised
masses throughout; in particular there is no division by a type of
zero rate. -/
noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem densities_sum (g : I → X → ℝ) (hg : ∀ i, Integrable (g i) μ)
    (hg₀ : ∀ i x, 0 ≤ g i x)
    (hs : Summable fun i => ∫ x, g i x ∂μ) :
    (∀ᵐ x ∂μ, Summable fun i => g i x) ∧ Integrable (fun x => ∑' i, g i x) μ := by
  let G (x : X) := ∑' i, ENNReal.ofReal (g i x)
  have hm (i : I) : AEMeasurable (fun x => ENNReal.ofReal (g i x)) μ :=
    (hg i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hM : AEMeasurable G μ := AEMeasurable.tsum hm
  have hG : ∫⁻ x,G x ∂μ ≠ ∞ := by
    unfold G
    rw [lintegral_tsum hm]
    have h (i : I) : ∫⁻ x, ENNReal.ofReal (g i x) ∂μ = ENNReal.ofReal (∫ x,g i x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hg i) (Eventually.of_forall (hg₀ i))).symm
    simp_rw [h]
    exact hs.tsum_ofReal_ne_top
  constructor
  · filter_upwards [ae_lt_top' hM hG] with x hx
    simpa only [ENNReal.toReal_ofReal (hg₀ _ _)] using
      (ENNReal.summable_toReal (f:=fun i => ENNReal.ofReal (g i x)) hx.ne)
  · have he : (fun x => ∑' i, g i x) = fun x => (G x).toReal := by
      funext x
      simpa only [ENNReal.toReal_ofReal (hg₀ _ _)] using
        (ENNReal.tsum_toReal_eq (f:=fun i => ENNReal.ofReal (g i x)) (fun _ => ENNReal.ofReal_ne_top)).symm
    rw [he]
    exact integrable_toReal_of_lintegral_ne_top hM hG

#print axioms densities_sum
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
open Real
variable {X I : Type*} [MeasurableSpace X] [Countable I]

omit [Countable I] in
theorem finite_cost_cap (s : Finset I) (a z τ : I → ℝ) {M : ℝ} (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i)
    (ht : ∀ i, cash (z i) ≤ z i * (τ i + log (a i)))
    (hn : ∀ i, a i = 0 → z i = 0)
    (hτ : ∀ i, 0 ≤ τ i) (hS : ∑ i ∈ s, a i ≤ M) :
    cash (∑ i ∈ s, z i) ≤ ∑ i ∈ s, z i * (τ i + |log M|) := by
  let b := ∑ i ∈ s, z i
  have hb : 0 ≤ b := sum_nonneg fun i _ => hz i
  rcases hb.eq_or_lt with he|he
  · change cash b ≤ _
    rw [←he,show cash 0 = 0 by simp [cash]]
    exact sum_nonneg fun i _ => mul_nonneg (hz i) (add_nonneg (hτ i) (abs_nonneg _))
  have h₁ (i : I) : z i * (1+log b) ≤ z i * (τ i + |log M|) + a i * (b/M) := by
    rcases (ha i).eq_or_lt with h|h
    · simp [hn i h.symm,h.symm]
    have hx := cash_support (hz i) (mul_pos h (div_pos he hM))
    rw [log_mul h.ne' (div_pos he hM).ne',log_div he.ne' hM.ne'] at hx
    linarith only [hx,ht i,mul_le_mul_of_nonneg_left (le_abs_self (log M)) (hz i)]
  have h₂ := sum_le_sum (s:=s) fun i _ => h₁ i
  rw [←sum_mul,sum_add_distrib,←sum_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hS (div_nonneg he.le hM.le)
  rw [mul_div_cancel₀ _ hM.ne'] at h₃
  change b * (1+log b) ≤ _ at h₂
  change b * log b ≤ _
  linarith only [h₂,h₃]

theorem density_cash_limit (μ : Measure X) [IsFiniteMeasure μ]
    (a τ : I → ℝ) (z : I → X → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hτ : ∀ i, 0 ≤ τ i) (hz : ∀ i x, 0 ≤ z i x)
    (hi : ∀ i, Integrable (z i) μ)
    (hm : ∀ i, (∫ x, z i x ∂μ) = a i)
    (ht : ∀ i x, cash (z i x) ≤ z i x * (τ i + log (a i)))
    (hn : ∀ i, a i = 0 → ∀ x, z i x = 0)
    (hs : Summable a) (hcost : Summable fun i => a i * τ i) :
    Integrable (fun x => cash (∑' i,z i x)) μ ∧
    Tendsto (fun s : Finset I => ∫ x, cash (∑ i ∈ s, z i x) ∂μ) atTop
      (𝓝 (∫ x, cash (∑' i, z i x) ∂μ)) := by
  let M := (∑' i,a i) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg ha) one_pos
  let g (i : I) (x : X) := z i x * (τ i + |log M|)
  have hi' (i : I) : Integrable (g i) μ := (hi i).mul_const _
  have hg (i : I) (x : X) : 0 ≤ g i x :=
    mul_nonneg (hz i x) (add_nonneg (hτ i) (abs_nonneg _))
  have hgs : Summable fun i => ∫ x, g i x ∂μ := by
    simp only [g,integral_mul_const,hm]
    simp only [mul_add]
    exact hcost.add (hs.mul_right _)
  obtain ⟨hA,hB⟩ := densities_sum μ g hi' hg hgs
  have hz' := (densities_sum μ z hi hz (by simp only [hm]; exact hs)).1
  let H (s : Finset I) (x : X) := cash (∑ i ∈ s, z i x)
  let H₀ (x : X) := cash (∑' i,z i x)
  have hMeas (s : Finset I) : AEStronglyMeasurable (H s) μ :=
    Real.continuous_mul_log.comp_aestronglyMeasurable
      (integrable_finsetSum s fun i _ => hi i).1
  have hCap (s : Finset I) : ∀ᵐ x ∂μ, ‖H s x‖ ≤ (∑' i,g i x) + 1 := by
    filter_upwards [hA] with x hx
    unfold H
    have hb := finite_cost_cap s a (fun i => z i x) τ hM ha (fun i => hz i x)
      (fun i => ht i x) (fun i h => hn i h x) hτ
      ((hs.sum_le_tsum s (fun i _ => ha i)).trans (le_add_of_nonneg_right one_pos.le))
    have hh := hx.sum_le_tsum s (fun i _ => hg i x)
    change cash _ ≤ ∑ i ∈ s, g i x at hb
    rw [Real.norm_eq_abs,abs_le]
    have hp : 0 ≤ ∑' i,g i x := tsum_nonneg fun i => hg i x
    have h0 : 0 ≤ ∑ i ∈ s,z i x := sum_nonneg fun i _ => hz i x
    have hl := cash_support h0 one_pos
    rw [log_one] at hl
    constructor <;> linarith only [hh,hp,hb,h0,hl]
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun s => H s x) atTop (𝓝 (H₀ x)) := by
    filter_upwards [hz'] with x hx
    exact Real.continuous_mul_log.continuousAt.tendsto.comp hx.hasSum
  have hInt : Integrable (fun x => (∑' i,g i x) + 1) μ := hB.add (integrable_const 1)
  refine ⟨hInt.mono' (aestronglyMeasurable_of_tendsto_ae _ hMeas hLim) ?_,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hMeas)
      (Eventually.of_forall hCap) hInt hLim⟩
  filter_upwards [ae_all_iff.mpr hCap,hLim] with x hx hy
  exact le_of_tendsto hy.norm (Eventually.of_forall hx)

#print axioms density_cash_limit
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X I : Type*} [MeasurableSpace X] [Countable I]

theorem normalize_bill (μ : Measure X) {z : X → ℝ} (f : Integrable z μ)
    (g : Integrable (fun x => cash (z x)) μ)
    {m : ℝ} (h : (∫ x, z x ∂μ) = m) (hm : m ≠ 0) :
    (∫ x, cash (z x) ∂μ) - cash m = m * ∫ x, cash (z x / m) ∂μ := by
  have hp (x) : cash (z x) - cash m * (z x / m) = m * cash (z x / m) := by
    have hi := scale_cash m (z x / m)
    rw [mul_div_cancel₀ _ hm] at hi
    linarith only [hi]
  rw [← integral_const_mul,← show (fun x => cash (z x) - cash m * (z x / m)) =
      (fun x => m * cash (z x / m)) from funext hp]
  rw [integral_sub g ((f.div_const m).const_mul _),integral_const_mul,integral_div,h,div_self hm,mul_one]

theorem densities_mass (μ : Measure X) (a : I → ℝ) (z : I → X → ℝ)
    (hz : ∀ i x, 0 ≤ z i x)
    (hi : ∀ i, Integrable (z i) μ)
    (hm : ∀ i, (∫ x, z i x ∂μ) = a i) (hs : Summable a) :
    (∫ x, ∑' i, z i x ∂μ) = ∑' i, a i := by
  have h : Summable fun i => ∫ x, ‖z i x‖ ∂μ := by
    simpa only [fun i x => Real.norm_of_nonneg (hz i x),hm] using
      (show Summable fun i => ∫ x, z i x ∂μ from by simp only [hm]; exact hs)
  rw [←integral_tsum_of_summable_integral_norm hi h]
  simp only [hm]

theorem countable_bill (μ : Measure X) [IsFiniteMeasure μ]
    (a τ : I → ℝ) (z : I → X → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hτ : ∀ i, 0 ≤ τ i) (hz : ∀ i x, 0 ≤ z i x)
    (hi : ∀ i, Integrable (z i) μ)
    (hm : ∀ i, (∫ x, z i x ∂μ) = a i)
    (ht : ∀ i x, cash (z i x) ≤ z i x * (τ i + Real.log (a i)))
    (hn : ∀ i, a i = 0 → ∀ x, z i x = 0)
    (hs : Summable a) (hcost : Summable fun i => a i * τ i) :
    Tendsto (fun s : Finset I => (∑ i ∈ s, a i * τ i) -
        (∫ x, cash (∑ i ∈ s, z i x) ∂μ) + cash (∑ i ∈ s,a i)) atTop
      (𝓝 ((∑' i,a i * τ i) -
         (∑' i,a i) * ∫ x,cash ((∑' i,z i x) / ∑' i,a i) ∂μ)) := by
  obtain ⟨hg,htend⟩ := density_cash_limit μ a τ z ha hτ hz hi hm ht hn hs hcost
  have he : (∫ x, cash (∑' i,z i x) ∂μ) - cash (∑' i,a i) =
      (∑' i,a i) * ∫ x,cash ((∑' i,z i x) / ∑' i,a i) ∂μ := by
    by_cases hm₀ : ∑' i,a i = 0
    · have h0 (i : I) := hn i (le_antisymm ((hs.le_tsum i (fun j _ => ha j)).trans_eq hm₀) (ha i))
      simp [hm₀,h0,cash]
    exact normalize_bill μ (densities_sum μ z hi hz (by simp only [hm]; exact hs)).2 hg
      (densities_mass μ a z hz hi hm hs) hm₀
  rw [←he,show ∀ x y z : ℝ,x - (y-z) = x-y+z from fun x y z => by ring]
  exact (Tendsto.sub hcost.hasSum htend).add
    (Real.continuous_mul_log.continuousAt.tendsto.comp hs.hasSum)

#print axioms countable_bill
end Response.SATModel.ReverseReport
end


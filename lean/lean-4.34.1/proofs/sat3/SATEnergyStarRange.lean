module

public import SATEnergyWordSaves
@[expose] public section

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
open Real
variable {X I : Type*} [MeasurableSpace X] [Countable I]

omit [Countable I] in
theorem finite_cost_tight (s : Finset I) (a z τ : I → ℝ) {M : ℝ} (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i)
    (ht : ∀ i, cash (z i) ≤ z i * (τ i + log (a i)))
    (hn : ∀ i, a i = 0 → z i = 0)
    (hS : ∑ i ∈ s, a i ≤ M) :
    cash (∑ i ∈ s, z i) ≤ ∑ i ∈ s, z i * (τ i + log M) := by
  let b := ∑ i ∈ s, z i
  have hb : 0 ≤ b := sum_nonneg fun i _ => hz i
  rcases hb.eq_or_lt with he|he
  · change cash b ≤ _
    rw [←he,show cash 0 = 0 by simp [cash]]
    refine le_of_eq (sum_eq_zero fun i hi => ?_).symm
    rw [←zero_mul (τ i + log M)]
    exact congrArg (· * (τ i + log M)) (le_antisymm
      ((single_le_sum (f:=z) (fun k _ => hz k) hi).trans_eq he.symm) (hz i))
  have h₁ (i : I) : z i * (1+log b) ≤ z i * (τ i + log M) + a i * (b/M) := by
    rcases (ha i).eq_or_lt with h|h
    · simp [hn i h.symm,h.symm]
    have hx := cash_support (hz i) (mul_pos h (div_pos he hM))
    rw [log_mul h.ne' (div_pos he hM).ne',log_div he.ne' hM.ne'] at hx
    linarith only [hx,ht i]
  have h₂ := sum_le_sum (s:=s) fun i _ => h₁ i
  rw [←sum_mul,sum_add_distrib,←sum_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hS (div_nonneg he.le hM.le)
  rw [mul_div_cancel₀ _ hM.ne'] at h₃
  change b * (1+log b) ≤ _ at h₂
  change b * log b ≤ _
  linarith only [h₂,h₃]


omit [Countable I] in
theorem finite_cost_range (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I)
    (a τ : I → ℝ) (z : I → X → ℝ) (ha : ∀ i,0 ≤ a i) (hz : ∀ i x,0 ≤ z i x)
    (hi : ∀ i,Integrable (z i) μ) (hm : ∀ i,(∫ x,z i x ∂μ) = a i)
    (hc : ∀ i x,cash (z i x) ≤ z i x * (τ i + log (a i)))
    (hn : ∀ i,a i=0 → ∀ x,z i x = 0)
    (hg : Integrable (fun x => cash (∑ i ∈ s,z i x)) μ) :
    cash (∑ i ∈ s,a i) ≤ (∫ x,cash (∑ i ∈ s,z i x) ∂μ) ∧
    (∫ x,cash (∑ i ∈ s,z i x) ∂μ) ≤ (∑ i ∈ s,a i * τ i) + cash (∑ i ∈ s,a i) := by
  let M := ∑ i ∈ s,a i
  have hm₀ : 0 ≤ M := sum_nonneg fun i _ => ha i
  rcases hm₀.eq_or_lt with h|h
  · have hz₀ (i : I) (hi : i ∈ s) : a i = 0 := le_antisymm
      ((single_le_sum (f:=a) (fun i _ => ha i) hi).trans_eq h.symm) (ha i)
    have ht (x) : ∑ i ∈ s,z i x = 0 := sum_eq_zero fun i hi => hn i (hz₀ i hi) x
    have hc₀ : ∑ i ∈ s,a i*τ i = 0 := sum_eq_zero fun i hi => by rw [hz₀ i hi,zero_mul]
    simp [ht,hc₀,show ∑ i ∈ s,a i = 0 from h.symm,cash]
  constructor
  · have hi' : Integrable (fun x => ∑ i ∈ s,z i x) μ := integrable_finsetSum _ fun i _=>hi i
    have h₁ := integral_mono (hi'.mul_const (1+log M)) (hg.add (integrable_const M))
      (fun x => cash_support (sum_nonneg (fun i _ => hz i x)) h)
    erw [integral_mul_const,integral_add hg (integrable_const M),integral_const,
      probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at h₁
    simp only [hm] at h₁
    unfold M at h₁
    unfold cash at *
    linarith only [h₁]
  · have hi' (i : I) : Integrable (fun x => z i x * (τ i + log M)) μ := (hi i).mul_const _
    have h₁ := integral_mono hg (integrable_finsetSum s fun i _=>hi' i)
      (fun x => finite_cost_tight s a (fun i => z i x) τ h ha (fun i => hz i x)
        (fun i => hc i x) (fun i he => hn i he x) le_rfl)
    rw [integral_finsetSum _ (fun i _ => hi' i)] at h₁
    simp only [integral_mul_const,hm] at h₁
    simp only [mul_add,sum_add_distrib,←sum_mul] at h₁
    exact h₁

#print axioms finite_cost_range
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical ENNReal Topology NNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {J K I : Type} [Countable J] [Fintype K] [Countable I]
    (Γ : K → ProbabilityMeasure (CompactPosterior J)) (p : J → ℝ) (w : I → K → J)
    (a : I → ℝ)

theorem jointBill_range
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j,p j ≤ 1)
    (hl : ∀ i,a i ≠ 0 → ∀ k,0 < p (w i k))
    (hb : ∀ k j,(posteriorBarycentre (Γ k : Measure _) j).toReal = p j)
    (hs : Summable a) (ht : Summable fun i => a i * taxOf p (w i)) :
    0 ≤ jointBill Γ p w a ∧ jointBill Γ p w a ≤ ∑' i, a i * taxOf p (w i) := by
  let μ : Measure (K → CompactPosterior J) := (ProbabilityMeasure.pi Γ : Measure (K → CompactPosterior J))
  let z (i) (q) := a i * readings p (w i) q
  have hz (i) (q) : 0 ≤ z i q := mul_nonneg (ha i) (readings_nonneg p (w i) hp q)
  have hi (i) : Integrable (z i) μ :=
    (continuous_const.mul (readings_cont p (w i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm (i) : (∫ q,z i q ∂μ) = a i := by
    by_cases h : a i = 0
    · simp [z,h]
    unfold z μ
    rw [integral_const_mul,readings_integral Γ p (w i) (hl i h) hb,mul_one]
  have he (s : Finset I) :
      0 ≤ finiteSaving (fun i : s => w i) (fun i : s => a i) p Γ ∧
      finiteSaving (fun i : s => w i) (fun i : s => a i) p Γ ≤ ∑ i ∈ s,a i * taxOf p (w i) := by
    rw [finite_subset_price]
    have hg : Continuous (fun q => cash (∑ i ∈ s,z i q)) :=
      Real.continuous_mul_log.comp (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (readings_cont p (w i)))
    obtain ⟨h₁,h₂⟩ := finite_cost_range μ s a (fun i => taxOf p (w i)) z ha hz hi hm
      (fun i => readings_cap p (w i) (a i) (ha i) hp (hl i))
      (fun i h q => by simp [z,h])
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    unfold z μ at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have hx := jointBill_approx Γ p w a ha hp hp' hl hb hs ht
  have h₁ := le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun s => (he s).1)
  have h₂ := le_of_tendsto_of_tendsto' hx ht.hasSum (fun s => (he s).2)
  constructor <;> linarith only [h₁,h₂]

#print axioms jointBill_range
end Response.SATModel.ReverseReport
end


module

public import SATEnergyCostHead
public import SATReverseCountablePosteriorPortTilt
@[expose] public section

/-! The honest, unnormalised density of one word.  Its cap is exact
at perfectly revealing incoming reports, irrespective of arity. -/
noncomputable section
open scoped Classical ENNReal Topology NNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {J K : Type} [Countable J] [Fintype K]
    (Γ : K → ProbabilityMeasure (CompactPosterior J)) (p : J → ℝ)

def readings (w : K → J) (q : K → CompactPosterior J) : ℝ :=
  ∏ k,(compactPosteriorCoeff (w k) (q k) : ℝ) / p (w k)

def taxOf (w : K → J) := ∑ k,-Real.log (p (w k))

omit [Fintype K] in
theorem posterior_mean (ν : ProbabilityMeasure (CompactPosterior J)) (j : J) :
    (∫ q, (compactPosteriorCoeff j q : ℝ) ∂(ν : Measure _)) =
      (posteriorBarycentre (ν : Measure _) j).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => NNReal.coe_nonneg _))
    ((NNReal.continuous_coe.comp (compactPosteriorCoeff j).continuous).aestronglyMeasurable)]
  simp only [ENNReal.ofReal_coe_nnreal,posteriorBarycentre]

theorem readings_integral (w : K → J) (hp : ∀ k, 0 < p (w k))
    (hb : ∀ k j,(posteriorBarycentre (Γ k : Measure _) j).toReal = p j) :
    (∫ q, readings p w q ∂(ProbabilityMeasure.pi Γ : Measure _)) = 1 := by
  let g := fun k (q : CompactPosterior J) => (compactPosteriorCoeff (w k) q : ℝ) / p (w k)
  have hi (k : K) : (∫ q,g k q ∂(Γ k : Measure _)) = 1 := by
    unfold g
    rw [integral_div,posterior_mean,hb,div_self (hp k).ne']
  change (∫ q : K → CompactPosterior J, ∏ k,g k (q k)
    ∂Measure.pi (fun k => (Γ k : Measure (CompactPosterior J)))) = 1
  rw [integral_fintype_prod_eq_prod g]
  simp only [hi,prod_const_one]

omit [Countable J] in
theorem readings_cont (w : K → J) : Continuous (readings p w) := by
  exact continuous_finsetProd _ fun k _ => (NNReal.continuous_coe.comp
    ((compactPosteriorCoeff (w k)).continuous.comp (continuous_apply k))).div_const _

omit [Countable J] in
theorem readings_nonneg (w : K → J) (hp : ∀ j, 0 ≤ p j) (q : K → CompactPosterior J) :
    0 ≤ readings p w q :=
  prod_nonneg (fun _ _ => div_nonneg (NNReal.coe_nonneg _) (hp _))

omit [Countable J] in
theorem readings_cap (w : K → J) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ j, 0 ≤ p j) (hq : a ≠ 0 → ∀ k, 0 < p (w k))
    (q : K → CompactPosterior J) :
    cash (a * readings p w q) ≤ a * readings p w q * (taxOf p w + Real.log a) := by
  by_cases haz : a = 0
  · simp [haz,cash]
  have h₀ := hq haz
  rw [scale_cash]
  suffices hh : cash (readings p w q) ≤ readings p w q * taxOf p w by
    unfold cash at *
    linarith only [mul_le_mul_of_nonneg_left hh ha]
  rcases (readings_nonneg p w hp q).eq_or_lt with h|h
  · simp [←h,cash]
  have hi : readings p w q ≤ ∏ k,(p (w k))⁻¹ := by
    refine prod_le_prod₀ (fun k _ => div_nonneg (NNReal.coe_nonneg _) (hp _)) ?_
    intro k _
    have hs : (compactPosteriorCoeff (w k) (q k) : ℝ) ≤ 1 := by
      change ((Real.toNNReal ((q k).val (w k) : ℝ)) : ℝ) ≤ 1
      rw [Real.coe_toNNReal _ ((q k).val (w k)).2.1]
      exact ((q k).val (w k)).2.2
    simpa only [one_div] using div_le_div_of_nonneg_right hs (hp (w k))
  unfold cash
  apply mul_le_mul_of_nonneg_left _ h.le
  refine (Real.log_le_log h hi).trans_eq ?_
  rw [Real.log_prod (fun k _ => inv_ne_zero (h₀ k).ne')]
  simp only [Real.log_inv,taxOf]

#print axioms readings_integral
#print axioms readings_cap
end Response.SATModel.ReverseReport
end

noncomputable section
open scoped Classical ENNReal Topology NNReal
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {J K I : Type} [Countable J] [Fintype K] [Countable I]
    (Γ : K → ProbabilityMeasure (CompactPosterior J)) (p : J → ℝ) (w : I → K → J)
    (a : I → ℝ)

def jointBill :=
  (∑' i,a i) * ∫ q, cash ((∑' i,a i * readings p (w i) q) / ∑' i,a i)
    ∂(ProbabilityMeasure.pi Γ : Measure _)

omit [Countable J] [Countable I] in
theorem finite_subset_price (s : Finset I) :
    finiteSaving (fun i : s => w i) (fun i : s => a i) p Γ =
      (∑ i ∈ s,a i * taxOf p (w i)) -
        (∫ q, cash (∑ i ∈ s,a i * readings p (w i) q)
          ∂(ProbabilityMeasure.pi Γ : Measure _)) + cash (∑ i ∈ s,a i) := by
  rw [finiteSaving,finiteCost]
  have h (i : I) (q : K → CompactPosterior J) :
      a i / (∏ k,p (w i k)) * ∏ k,(compactPosteriorCoeff (w i k) (q k) : ℝ) =
        a i * readings p (w i) q := by
    rw [readings,prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]
  simp only [h,taxOf]
  congr 2
  · exact Finset.sum_attach s (fun i => a i * ∑ k, -Real.log (p (w i k)))
  · refine integral_congr_ae (Eventually.of_forall fun q => congrArg cash ?_)
    exact Finset.sum_attach s (fun i => a i * readings p (w i) q)
  · exact Finset.sum_attach s a

theorem jointBill_approx
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j,p j ≤ 1)
    (hl : ∀ i,a i ≠ 0 → ∀ k,0 < p (w i k))
    (hb : ∀ k j,(posteriorBarycentre (Γ k : Measure _) j).toReal = p j)
    (hs : Summable a) (ht : Summable fun i => a i * taxOf p (w i)) :
    Tendsto (fun s : Finset I => finiteSaving (fun i : s => w i) (fun i : s => a i) p Γ)
      atTop (𝓝 ((∑' i, a i * taxOf p (w i)) - jointBill Γ p w a)) := by
  simp_rw [finite_subset_price]
  refine countable_bill (ProbabilityMeasure.pi Γ : Measure _) a (fun i => taxOf p (w i))
    (fun i q => a i * readings p (w i) q) ha
    (fun i => sum_nonneg fun k _ => neg_nonneg.mpr (Real.log_nonpos (hp _) (hp' _)))
    (fun i q => mul_nonneg (ha i) (readings_nonneg p (w i) hp q)) ?_ ?_
    (fun i => readings_cap p (w i) (a i) (ha i) hp (hl i)) ?_ hs ht
  · exact fun i => (continuous_const.mul (readings_cont p (w i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro i
    by_cases h : a i = 0
    · simp [h]
    rw [integral_const_mul,readings_integral Γ p (w i) (hl i h) hb,mul_one]
  · intro i h q
    rw [h,zero_mul]

#print axioms jointBill_approx
end Response.SATModel.ReverseReport
end


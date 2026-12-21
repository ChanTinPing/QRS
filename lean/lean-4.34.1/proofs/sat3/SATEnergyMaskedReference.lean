module

public import SATEnergyPocket
@[expose] public section

/-! Conditioning independent bits with prior vector x on any
(nonnegative) compatibility table. The output likelihood is the
normalizer evaluated at the realized posteriors divided by its value
at x. The statement allows repeated or unused bit configurations. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open ER
variable {I Q : Type} [Fintype I] [MeasurableSpace Q] {n : ℕ}

structure Trial (n : ℕ) (Q : Type) [MeasurableSpace Q] where
  x : Fin n → UnitInterval
  r : Fin n → Bool → ProbabilityMeasure Q
  q : Fin n → Q → UnitInterval
  cell : ∀ k, Cell (x k) (r k) (q k)

namespace Trial
variable (t : Trial n Q)

def ref (k : Fin n) := soup (t.x k) (t.r k)

instance ref_prob (k : Fin n) : IsProbabilityMeasure (t.ref k) := soup_prob _ _

def ground := Measure.pi t.ref
instance ground_prob : IsProbabilityMeasure t.ground := by unfold ground; infer_instance

def signal (b : Fin n → Bool) :=
  Measure.pi (fun k => report (t.x k) (t.r k) (b k))

instance signal_prob (b : Fin n → Bool) : IsProbabilityMeasure (t.signal b) := by
  unfold signal; infer_instance

def ratio (b : Fin n → Bool) (u : Fin n → Q) := ∏ k, factor (t.x k) (t.q k) (b k) (u k)

def cost (b : Fin n → Bool) := ∑ k,bitCost (t.x k) (t.r k) (t.q k) (b k)

theorem ratio_nn (b : Fin n → Bool) (u : Fin n → Q) : 0 ≤ t.ratio b u :=
  prod_nonneg fun _ _ => factor_nn _ _ _ _

theorem ratio_int (b : Fin n → Bool) : Integrable (t.ratio b) t.ground :=
  Integrable.fintype_prod_dep (μ:=t.ref)
    (f:=fun k => factor (t.x k) (t.q k) (b k)) (fun k => (t.cell k).density.int _)

theorem signal_density (b : Fin n → Bool) :
    t.signal b = t.ground.withDensity (fun u => ENNReal.ofReal (t.ratio b u)) := by
  unfold signal
  simp_rw [fun k => (t.cell k).with_density (b k)]
  exact pi_withDensity_actual_independent t.ref (fun k => factor (t.x k) (t.q k) (b k))
    (fun k => (t.cell k).density.int _) (fun k => factor_nn _ _ _)

omit [Fintype I] in
theorem ratio_channel (B : I → Fin n → Bool) :
    ChannelDensity t.ground (fun i => t.signal (B i)) (fun i => t.ratio (B i)) := by
  refine ⟨fun i => ae_of_all _ (t.ratio_nn (B i)),fun i => t.ratio_int _,?_⟩
  intro i S hs
  rw [signal_density,Measure.real,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal (t.ratio_int (B i)).integrableOn
       (ae_of_all _ (t.ratio_nn _)),ENNReal.toReal_ofReal (integral_nonneg (t.ratio_nn _))]

theorem price_int (b : Fin n → Bool) :
    Integrable (fun u => cash (t.ratio b u)) t.ground := by
  simp only [ratio,cash_product]
  apply integrable_finsetSum
  intro i _
  refine Integrable.fintype_prod_dep (μ:=t.ref)
    (f:=fun k y => @ite ℝ (i=k) (Classical.propDecidable _) (cash (factor (t.x k) (t.q k) (b k) y))
      (factor (t.x k) (t.q k) (b k) y)) ?_
  intro k
  by_cases h : i = k
  · simp only [ite_eq_left h]
    exact (t.cell k).int _
  simp only [ite_eq_right h]
  exact (t.cell k).density.int _

theorem price_eq (b : Fin n → Bool) : (∫ u,cash (t.ratio b u) ∂t.ground) = t.cost b :=
  owner_cash_sum t.ref (fun k => factor (t.x k) (t.q k) (b k))
    (fun k => (t.cell k).density.int _) (fun k => (t.cell k).int _)
    (fun k => (t.cell k).density.integral_one _)

def weights (x : Fin n → UnitInterval) (b : Fin n → Bool) := ∏ k, wt (x k) (b k)

def partition (B : I → Fin n → Bool) (m : I → ℝ) (x : Fin n → UnitInterval) :=
  ∑ i, m i * weights x (B i)

theorem likelihood (B : I → Fin n → Bool) (m a : I → ℝ)
    (ha : ∀ i,a i = m i * weights t.x (B i) / partition B m t.x) :
    ∀ᵐ u ∂t.ground, (∑ i,a i * t.ratio (B i) u) =
      partition B m (fun k => t.q k (u k)) / partition B m t.x := by
  have h (k : Fin n) := (Measure.tendsto_eval_ae_ae (μ:=t.ref) (i:=k)).eventually (t.cell k).bayes
  filter_upwards [ae_all_iff.mpr h] with u hu
  unfold partition
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [ha i,div_mul_eq_mul_div,div_eq_mul_inv,mul_assoc (m i) _ _]
  unfold weights ratio
  rw [←prod_mul_distrib]
  simp_rw [fun k => hu k (B i k)]
  rfl

def price (B : I → Fin n → Bool) (m : I → ℝ) :=
  ∫ u, cash (partition B m (fun k => t.q k (u k)) / partition B m t.x) ∂t.ground

theorem price_balance (B : I → Fin n → Bool) (m a : I → ℝ)
    (ha : ∀ i,a i = m i * weights t.x (B i) / partition B m t.x)
    (hn : ∀ i,0 ≤ a i) (ho : ∑ i,a i = 1) :
    t.price B m = (∑ i,a i * t.cost (B i)) - info a (fun i => t.signal (B i)) := by
  have h := t.ratio_channel B
  have hi (i : I) := t.price_int (B i)
  have hv := h.mixture_cash hn ho hi (h.int_aggregate hi a hn)
  simp_rw [t.price_eq] at hv
  refine Eq.trans (integral_congr_ae ?_) hv
  exact (t.likelihood B m a ha).mono fun u hu => congrArg cash hu.symm

end Trial
#print axioms Trial.likelihood
#print axioms Trial.price_balance
end Response.SATModel.ReverseReport.Cavity

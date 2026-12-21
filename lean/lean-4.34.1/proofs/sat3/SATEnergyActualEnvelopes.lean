module

public import SATEnergyStarDual
public import SATEnergySingleTag
public import SATEnergyPairIdentification
@[expose] public section

/-! The countable and potentially unbounded logarithms in both parts
of the actual functional, expressed as expected log prices. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d n : ℕ} {Γ : SignedReports d} {J : Type} [Countable J]
set_option maxHeartbeats 500000

abbrev Cube (d n : ℕ) := Fin n → Q d
def sheet (G : Fin n → ProbabilityMeasure (Q d)) : Measure (Cube d n) :=
  (ProbabilityMeasure.pi G : Measure _)

def mixture (p : J → ℝ) (W : J → Fin n → L d) (q : Cube d n) :=
  ∑' j,p j * readings portPrior (W j) q

theorem readings_envelope (G : Fin n → ProbabilityMeasure (Q d))
    (p : J → ℝ) (W : J → Fin n → L d)
    (ha : ∀ i,0 ≤ p i)
    (hl : ∀ i,p i ≠ 0 → ∀ k,0 < portPrior (W i k))
    (hb : ∀ k (j : L d),(posteriorBarycentre (G k : Measure (Q d)) j).toReal = portPrior j)
    (hs : Summable p) (ht : Summable fun i => p i * taxOf portPrior (W i)) :
    Envelope (sheet G) p (fun i => readings portPrior (W i)) (mixture p W) ∧
    (∫ q, mixture p W q ∂sheet G) = ∑' j,p j := by
  let z (i : J) (q : Cube d n) := p i * readings portPrior (W i) q
  have hp (j : L d) := (prior_bounds j).1
  have hz (i : J) (q : Cube d n) : 0 ≤ z i q := mul_nonneg (ha i) (readings_nonneg _ _ hp q)
  let _ : IsProbabilityMeasure (sheet G) := by unfold sheet; infer_instance
  have hi (i : J) : Integrable (z i) (sheet G) :=
    (continuous_const.mul (readings_cont portPrior (W i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm (i : J) : (∫ q,z i q ∂sheet G) = p i := by
    by_cases h : p i = 0
    · simp [h,z]
    unfold z sheet
    rw [integral_const_mul,readings_integral G portPrior (W i) (hl i h) hb,mul_one]
  have hq := density_cash_limit (sheet G) p (fun i => taxOf portPrior (W i)) z ha
    (fun i => sum_nonneg fun k _ => neg_nonneg.mpr (Real.log_nonpos (hp _) (prior_bounds _).2))
    hz hi hm (fun i => readings_cap _ _ _ (ha i) hp (hl i))
    (fun i h q => by simp [z,h]) hs ht
  obtain ⟨hs',hg⟩ := densities_sum (sheet G) z hi hz (by simp_rw [hm]; exact hs)
  refine ⟨⟨ha,(fun i => ae_of_all _ (readings_nonneg _ _ hp)),fun i =>
    (readings_cont portPrior (W i)).aestronglyMeasurable,
    hs'.mono fun _ h => h.hasSum,hg,hq.1⟩,densities_mass (sheet G) p z hz hi hm hs⟩

abbrev dup (d : ℕ) (j : L d) (_ : Fin 2) := j
abbrev words (d : ℕ) (t : PublicType) := Fin t.1 → L d
def raw (d : ℕ) (s : Bool) (t : PublicType) (w : words d t) := (wordRate d s t w).toReal

theorem pair_envelope (h : CountableFixed d Γ) :
    Envelope (Pair.law Γ) portPrior (fun j => readings portPrior (dup d j))
      (mixture portPrior (dup d)) := by
  exact (readings_envelope (Pair.incoming Γ) portPrior (dup d)
    (fun _ => (prior_bounds _).1)
    (fun _ hp _ => lt_of_le_of_ne (prior_bounds _).1 hp.symm)
    (fun k j => congrArg ENNReal.toReal (h.bary _ j))
    (Pair.prior_sum d).summable (Pair.tax_sum d)).1

theorem pair_credit (h : CountableFixed d Γ) :
    HasSum (fun j : L d => portPrior j * cross (Pair.law Γ) (mixture portPrior (dup d))
      (readings portPrior (dup d j))) (pairCharge Γ) := by
  rw [Pair.pair_eq h.bary]
  exact (pair_envelope h).credit

theorem star_envelope (h : CountableFixed d Γ) (s : Bool) (t : PublicType) :
    Envelope (sheet (visits Γ s t)) (raw d s t) (readings portPrior)
      (mixture (raw d s t) id) ∧
    (∫ q,mixture (raw d s t) id q ∂sheet (visits Γ s t)) = (typeRate d s t).toReal := by
  rw [typeRate,ENNReal.tsum_toReal_eq (native_word_lt d s t)]
  exact readings_envelope (visits Γ s t) (raw d s t) id
    (fun _ => ENNReal.toReal_nonneg)
    (fun w hw => positive_prior s t w (fun he => hw (by simp [raw,he])))
    (fun i j => congrArg ENNReal.toReal (h.bary _ j))
    (ENNReal.summable_toReal (native_type_lt d s t)) (type_tax d s t).summable

theorem star_credit (h : CountableFixed d Γ) (s : Bool) (t : PublicType)
    (ht : (typeRate d s t).toReal ≠ 0) :
    HasSum (fun w : words d t => raw d s t w *
      cross (sheet (visits Γ s t)) (mixture (raw d s t) id) (readings portPrior w))
      (starCharge Γ s t + cash (typeRate d s t).toReal) := by
  obtain ⟨he,hm⟩ := star_envelope h s t
  have hu := normalize_bill _ he.int he.price hm ht
  rw [active_charge,jointBill,(active_hs d s t).tsum_eq]
  have hv (q : Cube d t.1) : (∑' w : ActiveWord d s t,activeRate w * readings portPrior w.val q) =
      mixture (raw d s t) id q := active_trim d s t (fun w => readings portPrior w q)
  simp_rw [hv]
  rw [←show (∫ q,cash (mixture (raw d s t) id q) ∂sheet (visits Γ s t)) =
      (typeRate d s t).toReal * (∫ q,cash (mixture (raw d s t) id q / (typeRate d s t).toReal)
        ∂(ProbabilityMeasure.pi (visits Γ s t) : Measure _)) + cash (typeRate d s t).toReal from
       sub_eq_iff_eq_add.mp hu]
  exact he.credit

#print axioms pair_credit
#print axioms star_credit
end Response.SATModel.ReverseReport.Cavity

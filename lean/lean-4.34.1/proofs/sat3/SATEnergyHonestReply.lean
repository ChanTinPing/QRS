module

public import SATEnergySingleTag
public import SATEnergyFiniteHidden
public import SATReverseIndependentSlotLikelihood
public import SATReverseOwnerCost
@[expose] public section

/-! A canonical version of the report density at all letters, including
the null letters allowed in the four-state experiment. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d n : ℕ} {Γ : SignedReports d}
set_option maxHeartbeats 400000

theorem live_prior {j : L d} : Live j ↔ 0 < portPrior j := by
  let _ := portProb d
  constructor
  · exact fun h => ENNReal.toReal_pos h.edgeLaw (measure_ne_top _ _)
  · intro h
    change realSignedSocketIntensity d {j} ≠ 0
    rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne')
      (fun hj => h.ne' (by rw [portPrior,Measure.real,hj,ENNReal.toReal_zero]))

def canonical (j : L d) (q : Q d) : ℝ :=
  if Live j then (compactPosteriorCoeff j q : ℝ) / portPrior j else 1

theorem canonical_nn (j : L d) (q : Q d) : 0 ≤ canonical j q := by
  unfold canonical
  split
  · exact div_nonneg (NNReal.coe_nonneg _) (prior_bounds _).1
  exact zero_le_one

theorem canonical_cont (j : L d) : Continuous (canonical j) := by
  unfold canonical
  by_cases h : Live j
  · simp only [ite_eq_left h]
    exact (NNReal.continuous_coe.comp (compactPosteriorCoeff j).continuous).div_const _
  simp only [ite_eq_right h]
  exact continuous_const

theorem canonical_tilt (h : CountableFixed d Γ) (s : Bool) (j : L d) :
    (h.reply s j : Measure (Q d)) =
      (Γ s : Measure (Q d)).withDensity (fun q => ENNReal.ofReal (canonical j q)) := by
  by_cases hj : Live j
  · rw [h.reply_live s hj,posteriorPortTilt,h.bary]
    congr 1
    funext q
    rw [canonical,ite_eq_left hj, ENNReal.ofReal_div_of_pos (live_prior.mp hj),
      ENNReal.ofReal_coe_nnreal,portPrior,Measure.real,
      ENNReal.ofReal_toReal (by let _ := portProb d; exact measure_ne_top _ _)]
  · simp [CountableFixed.reply,hj,canonical]

theorem canonical_one (h : CountableFixed d Γ) (s : Bool) (j : L d) :
    (∫ q,canonical j q ∂(Γ s : Measure (Q d))) = 1 := by
  by_cases hj : Live j
  · simp only [canonical,ite_eq_left hj]
    rw [integral_div,posterior_mean,h.bary]
    exact div_self (live_prior.mp hj).ne'
  simp [canonical,hj]

def canonicalWord (w : Fin n → L d) (q : Fin n → Q d) : ℝ := ∏ i,canonical (w i) (q i)
theorem canonicalWord_cont (w : Fin n → L d) : Continuous (canonicalWord w) :=
  continuous_finsetProd _ fun i _ => (canonical_cont _).comp (continuous_apply i)

theorem canonicalWord_active {w : Fin n → L d} (h : ∀ i,0 < portPrior (w i)) :
    canonicalWord w = readings portPrior w := by
  funext q
  exact prod_congr rfl fun i _ => ite_eq_left (live_prior.mpr (h i))

def repLaw (G : HalfReader d) (side : Fin n → Bool) (w : Fin n → L d) :=
  Measure.pi (fun i => (G (side i) (w i) : Measure (Q d)))

instance repLaw_prob (G : HalfReader d) (side : Fin n → Bool) (w : Fin n → L d) :
    IsProbabilityMeasure (repLaw G side w) := by unfold repLaw; infer_instance

def base (Γ : SignedReports d) (side : Fin n → Bool) :=
  Measure.pi (fun i => (Γ (side i) : Measure (Q d)))

instance base_prob (Γ : SignedReports d) (side : Fin n → Bool) :
    IsProbabilityMeasure (base Γ side) := by unfold base; infer_instance

theorem word_density (h : CountableFixed d Γ) (side : Fin n → Bool) (w : Fin n → L d) :
    repLaw h.reply side w =
      (base Γ side).withDensity (fun q => ENNReal.ofReal (canonicalWord w q)) := by
  unfold repLaw
  simp_rw [canonical_tilt]
  exact pi_withDensity_actual_independent (fun i => (Γ (side i) : Measure (Q d)))
    (fun i => canonical (w i)) (fun i => (canonical_cont _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun _ => canonical_nn _)

theorem emission_channel {I : Type} (h : CountableFixed d Γ) (side : Fin n → Bool)
    (W : I → Fin n → L d) :
    ChannelDensity (base Γ side) (fun i => repLaw h.reply side (W i))
      (fun i => canonicalWord (W i)) := by
  have nn (i : I) (q : Fin n → Q d) : 0 ≤ canonicalWord (W i) q :=
    prod_nonneg fun _ _ => canonical_nn _ _
  have hi (i : I) : Integrable (canonicalWord (W i)) (base Γ side) :=
    (canonicalWord_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun i => ae_of_all _ (nn i),hi,?_⟩
  intro i S hS
  rw [word_density,Measure.real,withDensity_apply _ hS, ←ofReal_integral_eq_lintegral_ofReal
    (hi i).integrableOn (ae_of_all _ (nn i)),ENNReal.toReal_ofReal (integral_nonneg (nn i))]

def unitCost (Γ : SignedReports d) (s : Bool) (j : L d) :=
  ∫ q,cash (canonical j q) ∂(Γ s : Measure (Q d))

theorem word_cost (h : CountableFixed d Γ) (side : Fin n → Bool) (w : Fin n → L d) :
    (∫ q,cash (canonicalWord w q) ∂base Γ side) = ∑ i, unitCost Γ (side i) (w i) := by
  exact owner_cash_sum (fun i => (Γ (side i) : Measure (Q d))) (fun i => canonical (w i))
    (fun i => (canonical_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun i => (Real.continuous_mul_log.comp (canonical_cont _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun i => canonical_one h _ _)

#print axioms word_density
#print axioms emission_channel
#print axioms word_cost
end Response.SATModel.ReverseReport.Cavity

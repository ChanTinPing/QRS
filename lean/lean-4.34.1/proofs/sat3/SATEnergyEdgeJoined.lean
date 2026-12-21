module

public import SATEnergyPairTransfer
@[expose] public section
/-! Averaged edge estimate. The ε is uniform in the cutoff and in
the fixed report. No continuity in the countable hidden colour is used. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER
variable {d : ℕ} {Γ : SignedReports d} {K : Arms d} {ν κ : SAT.ChannelLaw}
set_option maxHeartbeats 680000

theorem weighted_total {f g : Flag → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f edgeFlags) (hj : Integrable g edgeFlags) :
    Integrable (flagExpect (fun z => f z + g z)) bareMarkLaw ∧
    (∫ x,flagExpect (fun z => f z + g z) x ∂bareMarkLaw) =
       (∫ z,f z ∂edgeFlags) + ∫ z,g z ∂edgeFlags := by
  obtain ⟨h,e⟩ := flag_average (hf.add hg) (hi.add hj)
  exact ⟨h,e.symm.trans (integral_add hi hj)⟩

theorem hrow_sum :
    Integrable (fun x => hrow (socketMass x.1)) bareMarkLaw ∧
      (∫ x,hrow (socketMass x.1) ∂bareMarkLaw) = H clauseBareLaw socketMass := by
  have hr : Rows clauseBareLaw socketMass := by
    refine ⟨ae_of_all _ (fun _ _ => measureReal_nonneg),fun i => ?_⟩
    apply (integrable_const (1:ℝ)).mono'
      (((measurable_pi_apply i).comp socketMass_meas).aestronglyMeasurable)
    exact ae_of_all _ fun p => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ socketMass p i from measureReal_nonneg)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine ⟨hr.cost.comp_fst _,?_⟩
  rw [bareMarkLaw,integral_fun_fst (fun x => hrow (socketMass x)),probReal_univ,one_smul]
  rfl

theorem pair_averaged (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    {ε C : ℝ} (hm : Modulus (Bool × Bool) ε C) :
    flux Γ A B true + flux Γ A B false + SAT.fee (invLaw ν) (invLaw κ) +
      H clauseBareLaw socketMass ≤ pairCharge Γ + hiddenAverage d +
        (ε + C * (reportError h K.read true + reportError h K.read false)) := by
  let _ : IsProbabilityMeasure bareMarkLaw := pointProb
  obtain ⟨hf,ef⟩ := weighted_total (flow_meas Γ A B true) (flow_meas Γ A B false)
    (flow_int h A B true) (flow_int h A B false)
  obtain ⟨hg,eg⟩ := weighted_total (leak_meas h K true) (leak_meas h K false)
    (leak_int h K true) (leak_int h K false)
  have hp : Integrable (edgeTrialPrice A B) bareMarkLaw := edgeTrialPrice_int A B
  have hh : (∫ x,edgeTrialPrice A B x ∂bareMarkLaw) = SAT.fee (invLaw ν) (invLaw κ) :=
    edgeTrialPrice_eq A B
  obtain ⟨hb,eb⟩ := edge_bill h
  obtain ⟨hr,er⟩ := hrow_sum
  have h₁ := integral_mono_ae ((hf.add hp).add hr)
    (hb.add ((integrable_const ε).add (hg.const_mul C))) (pair_pointwise h A B hm)
  rw [integral_add' (hf.add hp) hr,integral_add' hf hp,integral_add' hb
        ((integrable_const ε).add (hg.const_mul C)),integral_add' (integrable_const ε) (hg.const_mul C),
      integral_const,probReal_univ,one_smul,integral_const_mul,ef,eg,hh,eb,er,leak_total,
      leak_total] at h₁
  exact h₁

theorem edge_join (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (Γ : SignedReports d) (h : CountableFixed d Γ) (K : Arms d),
    (∀ s,reportError h K.read s ≤ δ) →
    ∀ (ν κ : SAT.ChannelLaw) (A : VPost K ν) (B : CPost K κ),
      flux Γ A B true + flux Γ A B false + SAT.fee (invLaw ν) (invLaw κ) ≤
      pairCharge Γ + ε := by
  have hm : 0 < ε/3 := by positivity
  obtain ⟨C,hC,h⟩ := global_modulus (Bool × Bool) _ hm
  let δ := ε / (6*(C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [edge_error _ hm] with d hd
  intro Γ hb K hk ν κ A B
  have hs : δ*(6*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hl := mul_le_mul_of_nonneg_left (add_le_add (hk true) (hk false)) hC
  linarith only [pair_averaged hb A B h,hl,hs,hδ,hd]

#print axioms edge_join
end Response.SATModel.ReverseReport.Cavity

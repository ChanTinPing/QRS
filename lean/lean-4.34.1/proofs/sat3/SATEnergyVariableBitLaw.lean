module

public import SATEnergyPulseLayer
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem filtered_mass {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → Fin n → Bool) (hf : Measurable f) (M : (Fin n→Bool) → ℝ) (p : Fin n → UnitInterval)
    {c : ℝ} (h : ∀ i, μ.real (f ⁻¹' {i}) = c*(M i*Trial.weights p i)) :
    ∀ i, μ.real (f ⁻¹' {i}) = starMass M p i := by
  have hh := sum_measureReal_preimage_singleton (μ:=μ) (f:=f) univ
    (fun i _ => (measurableSet_singleton i).preimage hf)
  simp only [h,←mul_sum,coe_univ,Set.preimage_univ,probReal_univ] at hh
  change c * Trial.partition id M p = 1 at hh
  intro i
  rw [h,starMass,eq_div_iff (right_ne_zero_of_mul_eq_one hh)]
  calc
    _ = (c * Trial.partition id M p) * (M i * Trial.weights p i) := by ring
    _ = _ := by rw [hh,one_mul]

theorem raw_child :
    ∀ᵐ p ∂wholeChildPrior.toMeasure, ∀ b : Bool,
    ((halfFullKernel p.1).prod (halfFullKernel p.2)).real (clauseBitEvent b) = wt (Cprior p) b := by
  change ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw, _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass,
    Measure.quasiMeasurePreserving_snd.ae halfFullKernel_root_mass] with p h₁ h₂
  have hPair : ((halfFullKernel p.1).prod (halfFullKernel p.2)) (clauseBitEvent true) =
      ENNReal.ofReal (Cprior p).val := by
    have hEq : clauseBitEvent true=variableBitEvent true ×ˢ variableBitEvent true := by
      ext r
      exact Bool.and_eq_true_iff
    rw [hEq,Measure.prod_prod,rawHalf_given_bit p.1 h₁ true,rawHalf_given_bit p.2 h₂ true]
    change ENNReal.ofReal (p.1 0).val*ENNReal.ofReal (p.2 0).val=_
    rw [← ENNReal.ofReal_mul (p.1 0).property.1]
    rfl
  intro b
  cases b
  · have he : clauseBitEvent false=(clauseBitEvent true)ᶜ := by
      ext z
      simp [clauseBitEvent]
    rw [he,measureReal_def,measure_compl (clauseBitEvent_measurable _) (measure_ne_top _ _),
      measure_univ,hPair,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (Cprior p).property.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Cprior p).property.2)]
    rfl
  · rw [measureReal_def,hPair,ENNReal.toReal_ofReal (Cprior p).property.1];rfl

def pulseRow (x : rawPair m n) (r : MarkedPath) := (pulses (gatherStar (pairStar x)) r) ∘ vi x

theorem pulseRow_meas (x : rawPair m n) : Measurable (pulseRow x) :=
  Measurable.of_eval fun k => (measurable_pi_apply (vi x k)).comp (pulses_m _)

theorem row_event (x : rawPair m n) (i : Fin (n+m) → Bool) :
    pulseRow x ⁻¹' {i} = pulses (gatherStar (pairStar x)) ⁻¹' {i ∘ (vi x).symm} := by
  ext r
  change pulseRow x r = i ↔ pulses _ r = _
  constructor
  · intro h
    rw [←h]
    funext k
    simp [pulseRow]
  · intro h
    funext k
    simp [pulseRow,h]

theorem v_actual (m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n,∀ i,
      (rootedVariableMarkedKernel (pairStar x)).real (pulseRow x ⁻¹' {i}) = vMass x i := by
  filter_upwards [on_layer true_pulse m n,line_ae raw_child m n] with x hx hy
  obtain ⟨c,_,hc⟩ := hx
  refine filtered_mass (pulseRow x) (pulseRow_meas x) (vMask m n) (Cprior ∘ vLine x)
    (c:=c.toReal) fun i => ?_
  rw [row_event,measureReal_def]
  change (halfFullKernel _ _).toReal = _
  rw [hc, ENNReal.toReal_mul]
  apply congrArg (c.toReal * ·)
  have left (j : Fin n) : (vi x).symm ⟨false,j⟩ = Fin.castAdd m j :=
    (vi x).symm_apply_eq.mpr (vi_left x j).symm
  have right (j : Fin m) : (vi x).symm ⟨true,j⟩ = Fin.natAdd n j :=
    (vi x).symm_apply_eq.mpr (vi_right x j).symm
  have hal : allowed (i ∘ (vi x).symm) ↔
      (∀ j : Fin n,i (Fin.castAdd m j)=false) ∨ (∀ j : Fin m,i (Fin.natAdd n j)=false) := by
    refine or_comm.trans (or_congr ?_ ?_)
    · exact forall_congr' fun j => by change i ((vi x).symm ⟨false,j⟩) = false ↔ _;exact iff_of_eq (congrArg (fun k => i k = false) (left j))
    · exact forall_congr' fun j => by change i ((vi x).symm ⟨true,j⟩) = false ↔ _;exact iff_of_eq (congrArg (fun k => i k = false) (right j))
  rw [if_congr hal rfl rfl]
  unfold vMask
  split
  · rw [one_mul,ENNReal.toReal_prod]
    symm
    refine Fintype.prod_equiv (vi x) _ _ fun k => ?_
    simp only [Function.comp_apply,Equiv.symm_apply_apply,raw_on_layer]
    exact (hy k (i k)).symm
  · simp

#print axioms v_actual
end Response.SATModel.ReverseReport.Cavity

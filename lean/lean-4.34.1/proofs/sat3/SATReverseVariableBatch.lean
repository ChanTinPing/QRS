module

public import SATReverseClauseTrialPrice
public import SATReverseLedgerFee
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

open SAT.Reflection

local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

def allQuiet (x : Fin n→UnitInterval) : UnitInterval :=
  ⟨∏ i,(x i).val,Finset.prod_nonneg fun k _=>(x k).property.1,
    Finset.prod_le_one₀ (fun k _=>(x k).property.1) (fun k _=>(x k).property.2)⟩

def noHits (x : Fin n→SAT.Input) : SAT.Input :=
  (allQuiet (Prod.fst ∘ x),allQuiet (Prod.snd ∘ x))

theorem noHits_meas (n : ℕ) : Measurable (noHits (n:=n)) := by
  unfold noHits allQuiet
  simp only [Function.comp_def]
  fun_prop

theorem noHits_law (μ : SAT.ChannelLaw) (n : ℕ) :
    MeasurePreserving noHits (Measure.pi fun _ : Fin n=>μ.toMeasure)
      (stepLaw μ n).toMeasure := by
  let τ := Measure.pi fun _ : Fin n=>μ.toMeasure
  let η : SAT.ChannelLaw := ⟨τ.map noHits,by
    constructor
    rw [Measure.map_apply (noHits_meas n) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have he : η = stepLaw μ n := by
    apply SAT.mixed_ext
    intro s t
    rw [step_moment]
    change (∫ p,SAT.mono s t p ∂τ.map noHits) = _
    rw [integral_map (noHits_meas n).aemeasurable (SAT.mono_cont s t).aestronglyMeasurable]
    have hh (x : Fin n→SAT.Input) : SAT.mono s t (noHits x) = ∏ i,SAT.mono s t (x i) := by
      simp only [SAT.mono,noHits,allQuiet,Function.comp_apply,←Finset.prod_pow,Finset.prod_mul_distrib]
    simp_rw [hh]
    rw [integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=μ.toMeasure) (SAT.mono s t),Fintype.card_fin]
    rfl
  exact ⟨noHits_meas n,congrArg ProbabilityMeasure.toMeasure he⟩

def sideBook (B : CPost K κ) (z : rawArm m × (Fin m→Q d)) :=
  noHits (fun i=>B.invPoint (z.1 i,z.2 i))

theorem sideBook_law (B : CPost K κ) (m : ℕ) :
    MeasurePreserving (sideBook B)
      ((Measure.pi (fun _=>Cground)) ⊗ₘ independentWord m (mixKernel Cprior_meas K.c_meas))
      (stepLaw (invLaw κ) m).toMeasure := by
  exact (noHits_law (invLaw κ) m).comp ((copies_preserving
    (B.inv_preserving Cprior_meas K.c_meas) m).comp (word_samples m Cground
      (mixKernel Cprior_meas K.c_meas)))

def vKernel (K : Arms d) (m n : ℕ) :=
  (independentWord m (mixKernel Cprior_meas K.c_meas)) ∥ₖ
    (independentWord n (mixKernel Cprior_meas K.c_meas))
instance vMarkov (K : Arms d) (m n : ℕ) : IsMarkovKernel (vKernel K m n) := by
  unfold vKernel;infer_instance

def vBook (B : CPost K κ) (z : rawPair m n × (Fin m→Q d) × (Fin n→Q d)) :=
  (sideBook B (z.1.1,z.2.1),sideBook B (z.1.2,z.2.2))

set_option maxHeartbeats 650000 in
theorem vBook_law (B : CPost K κ) (m n : ℕ) :
    MeasurePreserving (vBook B) ((pairLaw m n) ⊗ₘ vKernel K m n)
      (SAT.coupled (stepLaw (invLaw κ) m) (stepLaw (invLaw κ) n)) := by
  let W (k : ℕ) : Measure (rawArm k × (Fin k → Q d)) :=
    (Measure.pi (fun _ : Fin k => Cground)) ⊗ₘ independentWord k (mixKernel Cprior_meas K.c_meas)
  let rearrange (z : rawPair m n × (Fin m → Q d) × (Fin n → Q d)) :
      (rawArm m × (Fin m → Q d)) × (rawArm n × (Fin n → Q d)) :=
    ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hSamples : MeasurePreserving rearrange ((pairLaw m n) ⊗ₘ vKernel K m n)
      ((W m).prod (W n)) :=
    paired_samples (Measure.pi (fun _ : Fin m => Cground)) (Measure.pi (fun _ : Fin n => Cground))
      (independentWord m (mixKernel Cprior_meas K.c_meas))
      (independentWord n (mixKernel Cprior_meas K.c_meas))
  let book (z : (rawArm m × (Fin m → Q d)) × (rawArm n × (Fin n → Q d))) :
      SAT.Input × SAT.Input := (sideBook B z.1, sideBook B z.2)
  have hBooks : MeasurePreserving book
      ((W m).prod (W n)) (SAT.coupled (stepLaw (invLaw κ) m) (stepLaw (invLaw κ) n)) :=
    (sideBook_law B m).prod (sideBook_law B n)
  change MeasurePreserving (book ∘ rearrange) _ _
  exact MeasurePreserving.comp (f := rearrange) (g := book) (μb := (W m).prod (W n))
    hBooks hSamples

theorem calibrated_opposite (B : CPost K κ) : calibrated ρ₀ (invLaw κ) := by
  have hc := inv_cal (B.cal Cprior_meas K.c_meas Cprior_law)
  unfold σ₀ at hc
  rw [inv_scalar] at hc
  exact hc

theorem vBook_int (B : CPost K κ) (m n : ℕ) :
    Integrable (charged ∘ vBook B) ((pairLaw m n) ⊗ₘ vKernel K m n) := by
  have hs (a : ℕ) := ((calibrated_opposite B).step a).safe (Boundary.regular.safe_branch a)
  exact (vBook_law B m n).integrable_comp_of_integrable (SAT.fees_integrable (hs m) (hs n)).1

#print axioms vBook_law
#print axioms vBook_int
end Response.SATModel.ReverseReport.Cavity

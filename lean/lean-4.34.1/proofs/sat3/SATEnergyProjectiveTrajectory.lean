module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
@[expose] public section

/-!
# A coherent trajectory for adjacent projective probability laws

The next record is sampled by the actual conditional law of the refined
record given its coarse read. In particular it cannot randomly jump to a
different coarse read. This converts strict adjacent projection identities
to one common law, without assuming an independent resampling of past
records.
-/
noncomputable section
open scoped Classical ENNReal
namespace Response.SATModel.EnergyBridge
open MeasureTheory ProbabilityTheory Finset Preorder

private theorem map_compProd_comap_actual {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel B C) [IsMarkovKernel K]
    {f : A → B} (hf : Measurable f) :
    Measure.map (fun p : A × C => (f p.1,p.2)) (μ ⊗ₘ K.comap f hf) =
      (Measure.map f μ) ⊗ₘ K := by
  have hm : Measurable (fun p : A × C => (f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS,Measure.compProd_apply (hS.preimage hm),Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  rfl

section
variable {X : ℕ → Type} [∀ n,MeasurableSpace (X n)]
    [∀ n,StandardBorelSpace (X n)] [∀ n,Nonempty (X n)]
    (μ : (n : ℕ) → Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)]
    (coarse : (n : ℕ) → X (n+1) → X n) (hc : ∀ n,Measurable (coarse n))

def restoreKernel (n : ℕ) : Kernel (Π i : Iic n,X i) (X (n+1)) :=
  (condDistrib id (coarse n) (μ (n+1))).comap (fun p => p ⟨n,Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply (⟨n,Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))

instance (n : ℕ) : IsMarkovKernel (restoreKernel μ coarse n) := by
  unfold restoreKernel
  infer_instance

def projectiveTrajectory : Measure ((n : ℕ) → X n) :=
  Kernel.trajMeasure (μ 0) (restoreKernel μ coarse)

instance : IsProbabilityMeasure (projectiveTrajectory μ coarse) := by
  unfold projectiveTrajectory
  infer_instance

theorem initial_window_marginal :
    Measure.map (fun p : (n : ℕ) → X n => p 0) (projectiveTrajectory μ coarse) = μ 0 := by
  let e : ((i : Iic (0:ℕ)) → X i) ≃ᵐ X 0 := MeasurableEquiv.piUnique _
  have he : (fun p : (n : ℕ) → X n => p 0) = e ∘ frestrictLe 0 := rfl
  have hh : Measure.map (frestrictLe 0) (projectiveTrajectory μ coarse) = Measure.map e.symm (μ 0) := by
    unfold projectiveTrajectory Kernel.trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le (Nat.le_refl 0)]
    have hId : (frestrictLe₂ (Nat.le_refl 0) : ((i : Iic (0:ℕ)) → X i) → _) = id := rfl
    rw [Measure.deterministic_comp_eq_map,hId,Measure.map_id]
  rw [he,← Measure.map_map e.measurable (measurable_frestrictLe 0),hh,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm,Measure.map_id]

include hc

theorem joint_next_window (n : ℕ)
    (hprev : Measure.map (fun p : (n : ℕ) → X n => p n) (projectiveTrajectory μ coarse) = μ n)
    (hproj : Measure.map (coarse n) (μ (n+1)) = μ n) :
    Measure.map (fun p : (n : ℕ) → X n => (p n,p (n+1))) (projectiveTrajectory μ coarse) =
      Measure.map (fun y => (coarse n y,y)) (μ (n+1)) := by
  let h := fun p : ((i : Iic n) → X i) => p ⟨n,Finset.mem_Iic.mpr le_rfl⟩
  have hm : Measurable h := measurable_pi_apply (⟨n,Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)
  let J : ((i : Iic n) → X i) × X (n+1) → X n × X (n+1) := fun p => (h p.1,p.2)
  have hJ : Measurable J := (hm.comp measurable_fst).prodMk measurable_snd
  let P := projectiveTrajectory μ coarse
  have hp : Measure.map h (Measure.map (frestrictLe n) P) = μ n := by
    rw [Measure.map_map hm (measurable_frestrictLe n)]
    exact hprev
  have hb :
      Measure.map (frestrictLe n) P ⊗ₘ restoreKernel μ coarse n =
      Measure.map (fun p : (n : ℕ) → X n => (frestrictLe n p,p (n+1))) P :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hb' := congrArg (Measure.map J) hb
  change Measure.map J ((Measure.map (frestrictLe n) P) ⊗ₘ
     (condDistrib id (coarse n) (μ (n+1))).comap h hm) = _ at hb'
  rw [map_compProd_comap_actual _ _ hm,hp,← hproj,
    compProd_map_condDistrib (hc n).aemeasurable measurable_id.aemeasurable,
    Measure.map_map hJ ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1)))] at hb'
  exact hb'.symm

theorem all_window_marginals
    (hproj : ∀ n, Measure.map (coarse n) (μ (n+1)) = μ n) (n : ℕ) :
    Measure.map (fun p : (n : ℕ) → X n => p n) (projectiveTrajectory μ coarse) = μ n := by
  induction n with
  | zero => exact initial_window_marginal μ coarse
  | succ n ih =>
    have he := congrArg (Measure.map Prod.snd) (joint_next_window μ coarse hc n ih (hproj n))
    rw [Measure.map_map measurable_snd ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))),
      Measure.map_map measurable_snd (show Measurable (fun y : X (n+1) => (coarse n y,y)) from (hc n).prodMk measurable_id)] at he
    exact he.trans (Measure.map_id)

theorem all_windows_cohere
    (hproj : ∀ n, Measure.map (coarse n) (μ (n+1)) = μ n) :
    ∀ᵐ p ∂projectiveTrajectory μ coarse, ∀ n, p n = coarse n (p (n+1)) := by
  rw [ae_all_iff]
  intro n
  let D : Set (X n × X (n+1)) := {p | p.1 ≠ coarse n p.2}
  have hd : MeasurableSet D :=
    (measurableSet_eq_fun measurable_fst ((hc n).comp measurable_snd)).compl
  have hpair := joint_next_window μ coarse hc n (all_window_marginals μ coarse hc hproj n) (hproj n)
  rw [ae_iff]
  change (projectiveTrajectory μ coarse) ((fun p : (n : ℕ) → X n => (p n,p (n+1))) ⁻¹' D) = 0
  rw [← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))) hd,
    hpair,Measure.map_apply (show Measurable (fun y : X (n+1) => (coarse n y,y)) from (hc n).prodMk measurable_id) hd]
  simp [D]

end
#print axioms initial_window_marginal
#print axioms all_window_marginals
#print axioms all_windows_cohere
end Response.SATModel.EnergyBridge

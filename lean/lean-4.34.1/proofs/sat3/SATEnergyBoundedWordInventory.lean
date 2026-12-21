module

public import SATEnergyProjectedWordSockets
@[expose] public section

/-! After projection to a finite port alphabet and the degree cutoff,
the physical word measures really do become finite type-frequency
vectors, with exactly the same socket moment equations. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

def boundedWordSet (D : ℕ) : Set (CountedReport X) := {w | w.1≤D}
abbrev BoundedWord (X : Type) (D : ℕ) := {w : CountedReport X // w.1≤D}

def boundedWordEquiv (D : ℕ) : (Σ k : Fin (D+1),Fin k.val→X) ≃ BoundedWord X D where
  toFun p := ⟨⟨p.1.val,p.2⟩,Nat.lt_succ_iff.mp p.1.isLt⟩
  invFun p := ⟨⟨p.val.1,Nat.lt_succ_iff.mpr p.property⟩,p.val.2⟩
  left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,_⟩ => rfl

instance boundedWord_fintype (D : ℕ) : Fintype (BoundedWord X D) :=
  Fintype.ofEquiv _ (boundedWordEquiv D)

instance boundedWord_singleton (D : ℕ) : MeasurableSingletonClass (BoundedWord X D) := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  infer_instance

theorem boundedWordSet_measurable (D : ℕ) : MeasurableSet (boundedWordSet (X:=X) D) := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  exact (Set.to_countable _).measurableSet

theorem splitLargeWordLaw_ae_degree (ν : Measure (CountedReport X)) (D : ℕ) :
    ∀ᵐ w ∂splitLargeWordLaw ν D,w.1≤max D 1 := by
  rw [ae_iff]
  let S := {w : CountedReport X | ¬w.1≤max D 1}
  have hS : MeasurableSet S := (boundedWordSet_measurable (X:=X) (max D 1)).compl
  change splitLargeWordLaw ν D S=0
  unfold splitLargeWordLaw
  rw [Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable]
  have he (w : CountedReport X) : splitLargeWord D w S=0 := by
    unfold splitLargeWord
    by_cases hw : w.1≤D
    · rw [ite_eq_left hw,Measure.dirac_apply' _ hS]
      apply Set.indicator_of_notMem
      exact fun h => h (hw.trans (le_max_left _ _))
    · rw [ite_eq_right hw,Measure.sum_apply _ hS]
      rw [tsum_fintype]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Measure.dirac_apply' _ hS]
      apply Set.indicator_of_notMem
      exact fun h => h (le_max_right _ _)
  simp_rw [he,lintegral_zero]

def boundedWordLaw (μ : Measure (CountedReport X)) (D : ℕ) : Measure (BoundedWord X D) :=
  μ.comap Subtype.val

theorem boundedWordLaw_push (μ : Measure (CountedReport X)) (D : ℕ)
    (h : ∀ᵐ w ∂μ,w.1≤D) :
    Measure.map (Subtype.val : BoundedWord X D→CountedReport X) (boundedWordLaw μ D) = μ :=
  (map_comap_subtypeVal (boundedWordSet_measurable D) μ).trans
    (Measure.restrict_eq_self_of_ae_mem h)

def finitePortCount (w : CountedReport X) (a : X) : ℕ :=
  ∑ i : Fin w.1,if w.2 i=a then 1 else 0

omit [Fintype X] in
theorem wordSocketKernel_singleton (w : CountedReport X) (a : X) :
    wordSocketKernel w {a}=(finitePortCount w a:ℝ≥0∞) := by
  unfold wordSocketKernel finitePortCount
  rw [Measure.sum_apply _ (measurableSet_singleton a),tsum_fintype,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w.2 i=a <;> simp [Measure.dirac_apply',h]

theorem finiteWord_socket_equation (μ : Measure (CountedReport X)) (D : ℕ)
    (h : ∀ᵐ w ∂μ,w.1≤D) (a : X) :
    wordSocketLaw μ {a}=∑ w : BoundedWord X D, (boundedWordLaw μ D) {w}*(finitePortCount w.val a:ℝ≥0∞) := by
  let K := boundedWordLaw μ D
  unfold wordSocketLaw
  rw [Measure.bind_apply (measurableSet_singleton a) wordSocketKernel_measurable.aemeasurable]
  have hF : Measurable (fun w : CountedReport X => wordSocketKernel w {a}) :=
    (Measure.measurable_coe (measurableSet_singleton a)).comp wordSocketKernel_measurable
  conv_lhs => rw [← boundedWordLaw_push μ D h,lintegral_map hF measurable_subtypeVal]
  change (∫⁻ w : BoundedWord X D,wordSocketKernel w.val {a} ∂K)=_
  conv_lhs =>
    rw [← Measure.sum_smul_dirac K,lintegral_sum_measure,tsum_fintype]
  apply Finset.sum_congr rfl
  intro w _
  have hG : Measurable (fun w : BoundedWord X D => wordSocketKernel w.val {a}) := hF.comp measurable_subtypeVal
  rw [lintegral_smul_measure,lintegral_dirac' _ hG,wordSocketKernel_singleton,smul_eq_mul]

#print axioms splitLargeWordLaw_ae_degree
#print axioms finiteWord_socket_equation
end Response.SATModel.EnergyBridge

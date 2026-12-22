module

public import TrueFourCycleEffectiveOrderedPhaseVolume
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Matrix Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveOrderedPhaseMeasure (k : ℕ) (S : ℝ) : Measure (Fin k→ℝ) :=
  (Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)).restrict
    {x | EffectiveOrderedMarkWindow x k 0 S}

instance (k : ℕ) (S : ℝ) : IsFiniteMeasure (effectiveOrderedPhaseMeasure k S) := by
  unfold effectiveOrderedPhaseMeasure
  infer_instance

theorem effective_ordered_phase_measure_real (k : ℕ) {S : ℝ} (hS : 0≤S) :
    (effectiveOrderedPhaseMeasure k S).real Set.univ = S^k/(k.factorial:ℝ) := by
  let μ := Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)
  let E := {x : Fin k→ℝ | EffectiveOrderedMarkWindow x k 0 S}
  have hE : MeasurableSet E := effective_ordered_arm_window_measurable 0 S
  calc
    _ = ∫ _ : Fin k→ℝ,(1:ℝ) ∂μ.restrict E := by simp [effectiveOrderedPhaseMeasure,μ,E,Measure.real]
    _ = ∫ x,E.indicator (fun _=>(1:ℝ)) x ∂μ := (integral_indicator hE).symm
    _ = effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S))
        (fun _ _=>(1:ℝ)) 0 S := by
      unfold effectiveOrderedArmMass
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x∈E
      · rw [indicator_of_mem hx,ite_eq_left (show EffectiveOrderedMarkWindow x k 0 S from hx)]
        simp
      · rw [indicator_of_notMem hx,ite_eq_right (show ¬EffectiveOrderedMarkWindow x k 0 S from hx)]
    _ = _ := by
      simpa only [sub_zero] using effective_ordered_phase_volume k (S:=S) (a:=0) (b:=S)
        le_rfl hS le_rfl

theorem effective_duplicate_phase_ordered_aggregate
    (A B : ℝ→Matrix I I ℝ) {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hA : ∀ t i j,|A t i j|≤q)
    (hB1 : ∀ t i,rowAbs (B t) i≤p) (hB2 : ∀ t j,columnAbs (B t) j≤p)
    (k : ℕ) {S T U V : ℝ} (hS : 0≤S) (hT : 0≤T) (hU : 0≤U) (hV : 0≤V)
    (L R : ((Fin k→ℝ)×(Fin k→ℝ))→Matrix I I ℝ)
    (hL : ∀ z i,columnAbs (L z) i≤U) (hR : ∀ z j,rowAbs (R z) j≤V) :
    let μ := (effectiveOrderedPhaseMeasure k S).prod (effectiveOrderedPhaseMeasure k T)
    let D := fun z : (Fin k→ℝ)×(Fin k→ℝ)=>effectiveDuplicatePathProduct A B k z.1 (fun i=>z.2 i.rev)
    (∀ i j,Integrable (fun z=>(L z*D z*R z) i j) μ) →
    effectiveEntryAbsSum (effectiveEntryIntegral μ (fun z=>L z*D z*R z)) ≤
      (U*V)*(Fintype.card I : ℝ) * ((q*p*S*T)^k/(k.factorial:ℝ)^2) := by
  intro μ D hInt
  let C := (Fintype.card I : ℝ)*(q*p)^k
  have hI := effective_anchor_entry_sum_integral μ L D R (fun _=>C) (integrable_const _)
    hU hV hInt (Filter.Eventually.of_forall (fun z=>⟨hL z,hR z,
      effective_duplicate_path_product_entry_sum A B hp hq hA hB1 hB2 k z.1 _⟩))
  have hMass : μ.real Set.univ=
      (S^k/(k.factorial:ℝ))*(T^k/(k.factorial:ℝ)) := by
    unfold μ
    have he : (Set.univ : Set ((Fin k→ℝ)×(Fin k→ℝ)))=Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
    rw [Measure.real,he,Measure.prod_prod,ENNReal.toReal_mul]
    exact congrArg₂ (·*·) (effective_ordered_phase_measure_real k hS) (effective_ordered_phase_measure_real k hT)
  rw [integral_const,hMass] at hI
  refine hI.trans_eq ?_
  unfold C
  simp only [smul_eq_mul,mul_pow]
  ring

#print axioms effective_duplicate_phase_ordered_aggregate
end
end JSP960.TrueFourCycle

module

public import CriticalQueryActualLateNativeReferenceCyclicCondition
public import CriticalQueryActualLateNativeCyclicForestReferenceBridge
@[expose] public section

/-! The reference conditional forest cost is exactly paid by its
own nonforest probability, not by the true sample or a uniform
worst-case estimate over cyclic keys. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_reference_cyclic_key_has_bits
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (C : NativeLabelledCycleBlock r)
    (h : 0<eventProb (nativeERResidualLabelledLaw r q hq h1)
      (fun E=>nativeLabelledCycleKey r K E=C)) :
    ∃ w : Finset (Fin r)→Bool, erTriangleFree univ w ∧
      nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)=C := by
  classical
  let base := bitField (E:=Finset (Fin r)) q hq.le h1.le
  let P := criticalReferenceTFLaw (univ : Finset (Fin r)) q hq h1
  let read := nativeReferenceCycleBitsRead r
  let b := fun E=>nativeLabelledCycleKey r K E=C
  change 0<eventProb (nativeERResidualLabelledLaw r q hq h1) b at h
  have hQ : nativeERResidualLabelledLaw r q hq h1=mapLaw P read :=
    native_er_uniform_relabel_is_same_TF_law r q hq h1
  rw [hQ,native_eventProb_mapLaw_pullback,native_reference_TF_event_ratio] at h
  have hPos : 0<eventProb base (fun x=>erTriangleFree (univ : Finset (Fin r)) x ∧ b (read x)) := by
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn
      (eventProb_nonneg base (erTriangleFree univ)))) h
  obtain ⟨w,hw,_⟩ := native_positive_event_has_atom base
    (fun x=>erTriangleFree (univ : Finset (Fin r)) x ∧ b (read x)) hPos
  exact ⟨w,hw⟩

set_option maxHeartbeats 2800000 in
theorem native_reference_cyclic_forest_fibre_debt
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (C : NativeLabelledCycleBlock r) :
    let Q := nativeERResidualLabelledLaw r q hq h1
    let key := nativeLabelledCycleKey r K
    let P := nativeFiniteKeyFibre Q key C
    0<(mapLaw Q key).mass C →
    halfMassL1 (mapLaw P (nativeMaskedForestRead r C)) (nativeAcyclicERForestLaw r C q hq h1)≤
      eventProb P (fun E=>¬nativeCycleOutsideAcyclic r C E) := by
  classical
  intro Q key P h
  let A := fun E=>key E=C
  let B := nativeCycleOutsideAcyclic r C
  have hA : 0<eventProb Q A := by
    rwa [native_finite_key_mass] at h
  by_cases hB : 0<eventProb P B
  · have hP : P=nativeConditionalFiniteLaw Q A hA := by
      unfold P nativeFiniteKeyFibre
      rw [dite_eq_left hA]
    have hB' : 0<eventProb (nativeConditionalFiniteLaw Q A hA) B := hP ▸ hB
    have hAB : 0<eventProb Q (fun E=>A E∧B E) := by
      rw [native_conditioned_eventProb_ratio] at hB'
      by_contra! hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn hA.le)) hB'
    have hN := native_nested_finite_conditioning Q A B hA hB' hAB
    have hN' : nativeConditionalFiniteLaw P B hB=nativeConditionalFiniteLaw Q (fun E=>A E∧B E) hAB := by
      convert hN using 2
    obtain ⟨w,hw,hwKey⟩ := native_reference_cyclic_key_has_bits r K q hq h1 C hA
    have hR : mapLaw (nativeConditionalFiniteLaw P B hB) (nativeMaskedForestRead r C)=
        nativeAcyclicERForestLaw r C q hq h1 := by
      rw [hN']
      subst C
      exact native_reference_acyclic_key_conditional r K q hq h1 w hw hAB
    change halfMassL1 (mapLaw P (nativeMaskedForestRead r C)) (nativeAcyclicERForestLaw r C q hq h1)≤
      eventProb P (fun E=>¬B E)
    rw [←hR,←native_conditioning_half_l1_exact P B hB]
    exact halfMassL1_mapLaw_contraction _ _ _
  · change _≤eventProb P (fun E=>¬B E)
    rw [native_finite_event_zero_compl P B hB]
    exact native_halfMassL1_unit _ _

theorem native_reference_cyclic_forest_average_debt
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let Q := nativeERResidualLabelledLaw r q hq h1
    let key := nativeLabelledCycleKey r K
    nativeCycleConditionalTV r Q key (fun C=>nativeAcyclicERForestLaw r C q hq h1)≤
      eventProb Q (fun E=>¬nativeCycleOutsideAcyclic r (key E) E) := by
  classical
  intro Q key
  have hs (C : NativeLabelledCycleBlock r) :
      pathMean (nativeFiniteKeyFibre Q key C)
        (fun E=>if ¬nativeCycleOutsideAcyclic r C E then (1:ℝ) else 0)=
      eventProb (nativeFiniteKeyFibre Q key C) (fun E=>¬nativeCycleOutsideAcyclic r C E) := by
    unfold pathMean eventProb
    apply sum_congr rfl
    intro E _
    by_cases h : ¬nativeCycleOutsideAcyclic r C E <;> simp [h]
  have h := native_key_fibre_mean Q key
    (fun C E=>if ¬nativeCycleOutsideAcyclic r C E then (1:ℝ) else 0)
  simp_rw [hs] at h
  have hR : pathMean Q (fun E=>if ¬nativeCycleOutsideAcyclic r (key E) E then (1:ℝ) else 0)=
      eventProb Q (fun E=>¬nativeCycleOutsideAcyclic r (key E) E) := by
    unfold pathMean eventProb
    apply sum_congr rfl
    intro E _
    by_cases h : ¬nativeCycleOutsideAcyclic r (key E) E <;> simp [h]
  rw [←hR,←h]
  unfold nativeCycleConditionalTV pathMean
  apply sum_le_sum
  intro C _
  by_cases hp : 0<(mapLaw Q key).mass C
  · exact mul_le_mul_of_nonneg_left
      (native_reference_cyclic_forest_fibre_debt r K q hq h1 C hp) hp.le
  · rw [le_antisymm (le_of_not_gt hp) ((mapLaw Q key).nonneg C),zero_mul,zero_mul]

#print axioms native_reference_cyclic_forest_average_debt
end
end JSP960.CriticalQuery.FixedSample


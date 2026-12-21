module

public import SATEnergyAssembledWindowMeasure
@[expose] public section

/-!
# Actual normalizer and exact selected product law at each finite window

Before dividing by the local compatibility mass, the actual glued
window measure equals that mass times its true conditional BP law.
This identity includes both accepted and rejected countable words.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

theorem exactEncodedLaw_supported (p : WholeHalf) (d : ℕ) :
    ∀ᵐ S ∂exactEncodedLaw d p,S ⊆ boundedAddresses d p := by
  unfold exactEncodedLaw
  apply (ae_map_iff (Measurable.of_discrete (f := writeTapeCode d p)).aemeasurable
    (DiscreteMeasurableSpace.forall_measurableSet _)).mpr
  exact Eventually.of_forall (fun _=>filter_subset _ _)

theorem rawChildCodes_supported (p : WholeHalf) (d : ℕ) :
    ∀ᵐ S ∂rawChildCodes p d,∀ c,S c ⊆ boundedAddresses d (indexedPhysicalHalf p c) := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_eval (μ := fun i : PhysicalChildIndex p =>
    exactEncodedLaw d (indexedPhysicalHalf p i)) c).quasiMeasurePreserving.ae
      (exactEncodedLaw_supported _ _)

theorem physical_child_good (p : WholeHalf) (hp : goodBare p) (c : PhysicalChildIndex p) :
    goodBare (indexedPhysicalHalf p c) := by
  rcases c with ⟨s,i,b⟩
  exact ⟨wholeChild_coherent _ hp.1,actualChild_interior hp.2 s i b⟩

theorem assembledWindow_preimage {p : WholeHalf} {S : TrueAddressCode} {d : ℕ}
    (hs : S ⊆ boundedAddresses (d+1) p) :
    assembledWindow p ⁻¹' {S} ∩ keptChildCodes p =
      if codeLegal p S then {childrenOfCode p S} else ∅ := by
  ext C
  have he := joinedCodes_iff hs (assembledWarning p C) C
  change (joinedCodes p (assembledWarning p C) C = S ∧ rootCodesCompatible p C) ↔ _
  rw [he]
  have h' :
      (assembledWarning p (childrenOfCode p S) = decide ([] ∈ S) ∧
        rootCodesCompatible p (childrenOfCode p S)) ↔ codeLegal p S := by
    rw [rootCodesCompatible,assembledWarning,childRootSafe_decompose,childRootSafe_decompose]
    unfold codeLegal
    simp only [decide_eq_decide,iff_comm]
  by_cases hj : C = childrenOfCode p S
  · subst C
    simp only [and_true]
    rw [h']
    by_cases hl : codeLegal p S <;> simp [hl]
  · by_cases hl : codeLegal p S <;> simp [hl,hj]

theorem assembledWindow_exact (p : WholeHalf) (hp : goodBare p) (d : ℕ) :
    Measure.map (assembledWindow p) ((rawChildCodes p d).restrict (keptChildCodes p)) =
      ENNReal.ofReal (windowNormalizer p) • exactEncodedLaw (d+1) p := by
  apply Measure.ext_of_singleton
  intro S
  let f := assembledWindow p
  have hf : Measurable f := Measurable.of_discrete
  rw [Measure.map_apply hf (measurableSet_singleton _),Measure.restrict_apply
    (hf (measurableSet_singleton _)),_root_.smul_apply,exactEncodedLaw_atom _ _ _ hp]
  change rawChildCodes p d (assembledWindow p ⁻¹' {S} ∩ keptChildCodes p) =
    ENNReal.ofReal (windowNormalizer p) *
      (if S ⊆ boundedAddresses (d+1) p then ENNReal.ofReal (codedEntry (d+1) p S) else 0)
  by_cases hs : S ⊆ boundedAddresses (d+1) p
  · rw [ite_eq_left hs,assembledWindow_preimage hs,codedStep_factor]
    by_cases hl : codeLegal p S
    · rw [ite_eq_left hl,ite_eq_left hl]
      unfold rawChildCodes
      rw [Measure.pi_singleton]
      simp_rw [show ∀ c : PhysicalChildIndex p,
        exactEncodedLaw d (indexedPhysicalHalf p c) {childrenOfCode p S c} =
          ENNReal.ofReal (codedEntry d (indexedPhysicalHalf p c) (childrenOfCode p S c)) by
        intro c
        rw [exactEncodedLaw_atom _ _ _ (physical_child_good p hp c),ite_eq_left (childOfCode_supported p S d hs c)]]
      have hW := visibleOneNormalizer_pos p hp
      rw [← ENNReal.ofReal_prod_of_nonneg
        (fun c _ => by rw [codedEntry_is_actual_weight _ _ _ (physical_child_good p hp c).1
          (physical_child_good p hp c).2]; exact (physicalTapeLaw _ _).nonneg _),
        ← ENNReal.ofReal_mul hW.le, mul_div_cancel₀ _ hW.ne']
    · simp [hl]
  · rw [ite_eq_right hs,mul_zero]
    have hzero : ∀ᵐ C ∂rawChildCodes p d,C ∉ assembledWindow p ⁻¹' {S} ∩ keptChildCodes p := by
      filter_upwards [rawChildCodes_supported p d] with C hC
      rintro ⟨he,_⟩
      change assembledWindow p C = S at he
      apply hs
      rw [← he]
      exact joinedCodes_supported p _ C d hC
    have he : {a | ¬a ∉ assembledWindow p ⁻¹' {S} ∩ keptChildCodes p} =
        assembledWindow p ⁻¹' {S} ∩ keptChildCodes p := by ext a; simp
    rw [← he]
    exact ae_iff.mp hzero

#print axioms assembledWindow_preimage
#print axioms assembledWindow_exact
end Response.SATModel.EnergyBridge

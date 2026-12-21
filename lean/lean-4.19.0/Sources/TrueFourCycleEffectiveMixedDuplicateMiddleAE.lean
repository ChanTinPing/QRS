module

public import TrueFourCycleEffectiveDuplicateOccupiedIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_duplicate_long_occupied_integral_ae
    (A B : ℝ→Matrix I I ℝ) (K k : ℕ) {p q d U V S T : ℝ}
    (hp : 1≤p) (hq : 0≤q) (hd : 0≤d) (hU : 0≤U) (hS : 0≤S) (hT : 0≤T)
    (hA : ∀ t i j,|A t i j|≤q) (hB : ∀ t i j,0≤B t i j)
    (hBr : ∀ t j,rowAbs (B t) j≤p)
    (hFlat : ∀ ts : List ℝ,ts.length=K → ∀ i j,|(ts.map B).prod i j|≤d)
    (hLen : K≤k)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (L R : ((Fin k→ℝ)×(Fin k→ℝ))→Matrix I I ℝ)
    :
    let μ := (effectiveOrderedPhaseMeasure k S).prod (effectiveOrderedPhaseMeasure k T)
    (∀ᵐ z ∂μ,(∀ i,rowAbs (L z) i≤U) ∧ ∀ j,columnAbs (R z) j≤V) →
    let D := fun z : (Fin k→ℝ)×(Fin k→ℝ)=>effectiveDuplicatePathProduct A B k z.1 (fun i=>z.2 i.rev)
    (∀ i j,Integrable (fun z=>(L z*D z*R z) i j) μ) →
    effectiveOccupiedAbs M (effectiveEntryIntegral μ (fun z=>L z*D z*R z)) ≤
      (∑ i,∑ j,M i j)*d*U*V*((q*p*S*T)^k/(k.factorial:ℝ)^2) := by
  intro μ hLR D hInt
  let b := q^k*d*p^k
  have hD (z i j) : |D z i j|≤b := by
    apply (effective_duplicate_long_word_flat A B K k (zero_le_one.trans hp) hq hd hA hB hBr hFlat hLen
      z.1 (fun i=>z.2 i.rev) i j).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.sub_le _ _)) (by positivity)
  have hb : 0≤b := by unfold b; positivity
  have hZ (z i j) (hL : ∀ i,rowAbs (L z) i≤U) (hR : ∀ j,columnAbs (R z) j≤V) : |(L z*D z*R z) i j|≤b*U*V :=
    effective_product_flat_entry_col _ _ (mul_nonneg hb hU)
      (fun i j=>effective_product_flat_entry_row _ _ hb (hD z) hL i j) hR i j
  have hM0 : ∀ᵐ z ∂μ,effectiveOccupiedAbs M (L z*D z*R z)≤(∑ i,∑ j,M i j)*(b*U*V) := by
    filter_upwards [hLR] with z hz
    unfold effectiveOccupiedAbs
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
      mul_le_mul_of_nonneg_left (hZ z i j hz.1 hz.2) (hM _ _)
  have hI := effective_occupied_abs_integral_le μ M _ hInt hM
    (fun _=>(∑ i,∑ j,M i j)*(b*U*V)) (integrable_const _) hM0
  have hMass : μ.real Set.univ=
      (S^k/(k.factorial:ℝ))*(T^k/(k.factorial:ℝ)) := by
    unfold μ
    have he : (Set.univ : Set ((Fin k→ℝ)×(Fin k→ℝ)))=Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
    rw [Measure.real,he,Measure.prod_prod,ENNReal.toReal_mul]
    exact congrArg₂ (·*·) (effective_ordered_phase_measure_real k hS) (effective_ordered_phase_measure_real k hT)
  rw [integral_const,hMass,smul_eq_mul] at hI
  refine hI.trans_eq ?_
  unfold b
  simp only [mul_pow]
  ring

#print axioms effective_duplicate_long_occupied_integral_ae
end
end JSP960.TrueFourCycle



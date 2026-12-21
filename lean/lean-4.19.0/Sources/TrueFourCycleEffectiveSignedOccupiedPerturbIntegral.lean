module

public import TrueFourCycleEffectiveSignedOccupiedPerturb
public import TrueFourCycleEffectiveOccupiedClosureIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

set_option maxHeartbeats 1700000 in
theorem effective_occupied_flat_word_difference_integrated (μ : Measure X)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (A A₀ U U₀ : X→Matrix I I ℝ) (P q : X→ℝ) {d κ : ℝ}
    (hd : 0≤d) (hκ : 0≤κ)
    (hB : ∀ᵐ x ∂μ, (∀ i j,|A₀ x i j|≤d) ∧ (∀ i j,|A x i j-A₀ x i j|≤κ*d) ∧
      (∀ j,columnAbs (U x) j≤P x) ∧ (∀ j,columnAbs (U x-U₀ x) j≤q x))
    (hI : ∀ i j,Integrable (fun x=>(A x*U x-A₀ x*U₀ x) i j) μ)
    (hQ : Integrable (fun x=>κ*P x+q x) μ) :
    effectiveOccupiedAbs M (effectiveEntryIntegral μ (fun x=>A x*U x-A₀ x*U₀ x))≤
      (∑ i,∑ j,M i j)*d*(∫ x,κ*P x+q x ∂μ) := by
  let Z := fun x=>A x*U x-A₀ x*U₀ x
  let r := fun x=>effectiveOccupiedAbs M (Z x)
  have hTerm (i j : I) : Integrable (fun x=>M i j*|Z x i j|) μ := (hI i j).abs.const_mul _
  have hR : Integrable r μ := by
    unfold r effectiveOccupiedAbs
    exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hTerm i j))
  have hRHS : Integrable (fun x=>(∑ i,∑ j,M i j)*(d*(κ*P x+q x))) μ :=
    (hQ.const_mul d).const_mul _
  have hR₀ : ∀ᵐ x ∂μ,r x≤(∑ i,∑ j,M i j)*(d*(κ*P x+q x)) := by
    filter_upwards [hB] with x hx
    exact effective_occupied_flat_word_difference M (A x) (A₀ x) (U x) (U₀ x)
      hd hκ hM hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  unfold effectiveOccupiedAbs effectiveEntryIntegral
  calc
    _ ≤ ∑ i,∑ j,M i j * (∫ x,|Z x i j| ∂μ) := by
      refine Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>?_))
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hM i j)
    _ = ∫ x,r x ∂μ := by
      unfold r effectiveOccupiedAbs
      rw [integral_finset_sum (s:=Finset.univ) (f:=fun i (x : X)=>∑ j,M i j*|Z x i j|)
        (fun i _=>integrable_finset_sum _ fun j _=>hTerm i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum (s:=Finset.univ) (f:=fun j (x : X)=>M i j*|Z x i j|)
        (fun j _=>hTerm i j)]
      simp only [integral_const_mul]
    _ ≤ ∫ x,(∑ i,∑ j,M i j)*(d*(κ*P x+q x)) ∂μ :=
      integral_mono_ae hR hRHS hR₀
    _ = _ := by rw [integral_const_mul,integral_const_mul]; ring

#print axioms effective_occupied_flat_word_difference_integrated
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveSignedResourceProxyTetraReadMoment
public import TrueFourCycleEffectiveSignedResourceProxyTetraCancellation
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section

/-- Simultaneous readout on any subset of the three seeds.  Only the
actual winner can delete a queried seed; use disjointness of winners
rather than factorizing their indicators. -/
theorem effective_tetra_read_moment_ae
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset I) (A B : I→Set Ω)
    (hA : ∀ i∈J,MeasurableSet (A i)) (hB : ∀ i∈J,MeasurableSet (B i))
    (hD : (↑J : Set I).Pairwise (fun i j=>AEDisjoint μ (B i) (B j))) :
    let K := ⋂ i∈J,A i
    let μJ := (μ K)⁻¹ • μ.restrict K
    μ K≠0 →
      μ.real (⋂ i∈J,(A i\B i))=μ.real K*(1-∑ i∈J,μJ.real (B i)) := by
  intro K μJ hK0
  have hK : MeasurableSet K := MeasurableSet.biInter (Finset.countable_toSet J) hA
  have hEq : (⋂ i∈J,(A i\B i)) = K\(⋃ i∈J,K∩B i) := by
    ext ω
    simp only [K,mem_iInter,mem_diff,mem_iUnion,mem_inter_iff]
    constructor
    · intro H
      exact ⟨fun i hi=>(H i hi).1,fun ⟨i,hi,_,h⟩=>(H i hi).2 h⟩
    · rintro ⟨HA,HB⟩ i hi
      exact ⟨HA i hi,fun H=>HB ⟨i,hi,HA,H⟩⟩
  have hD' : (↑J : Set I).Pairwise (fun i j=>AEDisjoint μ (K∩B i) (K∩B j)) := by
    intro i hi j hj hij
    exact (hD hi hj hij).mono inter_subset_right inter_subset_right
  have hMeas : MeasurableSet (⋃ i∈J,K∩B i) :=
    MeasurableSet.biUnion (Finset.countable_toSet J) (fun i hi=>hK.inter (hB i hi))
  have hSub : (⋃ i∈J,K∩B i) ⊆ K := by
    intro ω hω
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hω
    exact h.1
  have hSum : μ.real (⋃ i∈J,K∩B i) = ∑ i∈J,μ.real (K∩B i) :=
    measureReal_biUnion_finset₀ hD' (fun i hi=>(hK.inter (hB i hi)).nullMeasurableSet)
  rw [hEq,measureReal_diff hSub hMeas,hSum]
  have hScale (i : I) (hi : i∈J) : μ.real K*μJ.real (B i)=μ.real (K∩B i) := by
    unfold μJ Measure.real
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hB i hi),
      ENNReal.toReal_mul,ENNReal.toReal_inv,←mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos hK0 (measure_ne_top _ _)).ne',one_mul,inter_comm]
  rw [mul_sub,mul_one,Finset.mul_sum]
  congr 1
  exact (Finset.sum_congr rfl hScale).symm

#print axioms effective_tetra_read_moment_ae
end
end JSP960.TrueFourCycle



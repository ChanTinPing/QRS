module

public import TrueFourCycleRestoreNamedPair
public import TrueFourCycleEffectiveHeterogeneousMarginal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators Classical ENNReal
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def restoreSparseRead (A : Set I) (e : A ↪ J) (z : J→ℝ) (i : I) : ℝ :=
  if h : i∈A then z (e ⟨i,h⟩) else 0

def restoreSparseLaw (A : Set I) (e : A ↪ J) (ν : J→Measure ℝ) (i : I) : Measure ℝ :=
  if h : i∈A then ν (e ⟨i,h⟩) else Measure.dirac 0

/-- A physical lifetime bank is projected only onto the actually live
    distinct resources. Absent resources are fixed zeros and consume
    no fresh independent coordinate. -/
theorem restore_sparse_read_preserving (A : Set I) (e : A ↪ J)
    (ν : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)] :
    MeasurePreserving (restoreSparseRead A e)
      (Measure.pi ν) (Measure.pi (restoreSparseLaw A e ν)) := by
  let : Fintype A := Subtype.fintype _
  let f := restoreSparseRead A e
  let τ := restoreSparseLaw A e ν
  let (i : I) : IsProbabilityMeasure (τ i) := by
    by_cases hi : i∈A
    · simpa only [τ,restoreSparseLaw,dite_eq_left hi] using (inferInstance : IsProbabilityMeasure (ν (e ⟨i,hi⟩)))
    · simpa only [τ,restoreSparseLaw,dite_eq_right hi] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0:ℝ)))
  have hf : Measurable f := Measurable.of_eval (fun i=>by
    by_cases hi : i∈A
    · simpa only [f,restoreSparseRead,dite_eq_left hi] using measurable_pi_apply (e ⟨i,hi⟩)
    · simpa only [f,restoreSparseRead,dite_eq_right hi] using (measurable_const : Measurable fun _ : J→ℝ=>(0:ℝ)))
  refine ⟨hf,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hS)]
  by_cases h : ∀ i,i∉A → 0∈S i
  · have hSet : f ⁻¹' Set.univ.pi S =
        (fun z : J→ℝ=>fun i : A=>z (e i)) ⁻¹' Set.univ.pi (fun i : A=>S i) := by
      ext z
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      constructor
      · intro hz i
        simpa only [f,restoreSparseRead,dite_eq_left i.property] using hz i
      · intro hz i
        by_cases hi : i∈A
        · simpa only [f,restoreSparseRead,dite_eq_left hi] using hz ⟨i,hi⟩
        · simpa only [f,restoreSparseRead,dite_eq_right hi] using h i hi
    rw [hSet,(effective_heterogeneous_clock_marginal ν e).measure_preimage
      (MeasurableSet.univ_pi (fun i : A=>hS i)).nullMeasurableSet,Measure.pi_pi]
    have hF : ∀ i∉A,τ i (S i)=1 := by
      intro i hi
      simp [τ,restoreSparseLaw,hi,Measure.dirac_apply_of_mem (h i hi)]
    have hProd : (∏ i : I,τ i (S i)) = ∏ i : A,ν (e i) (S i) := by
      rw [←Finset.prod_filter_of_ne (s:=Finset.univ) (p:=fun i=>i∈A)
        (f:=fun i=>τ i (S i)) (fun i _ hi=>by by_contra hA; exact hi (hF i hA))]
      rw [Finset.prod_subtype (p:=fun i=>i∈A) (Finset.univ.filter (fun i=>i∈A)) (fun i=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) (fun i=>τ i (S i))]
      apply Finset.prod_congr rfl
      intro i _
      simp only [τ,restoreSparseLaw,dite_eq_left i.property]
    exact hProd.symm
  · push Not at h
    obtain ⟨i,hA,h0⟩ := h
    have hE : f ⁻¹' Set.univ.pi S=(∅:Set (J→ℝ)) := by
      ext z
      constructor
      · intro hz
        have hi := (Set.mem_univ_pi.mp hz) i
        exact False.elim (h0 (by simpa only [f,restoreSparseRead,dite_eq_right hA] using hi))
      · intro hz
        exact False.elim hz
    rw [hE,measure_empty]
    symm
    change (∏ j : I,τ j (S j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [τ,restoreSparseLaw,hA,hS i,h0])

end
end JSP960.TrueFourCycle

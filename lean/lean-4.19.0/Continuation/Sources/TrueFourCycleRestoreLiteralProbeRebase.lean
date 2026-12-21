module

public import TrueFourCycleRestoreCalibrationBudget
public import TrueFourCycleRestorePrivateCalibration
public import TrueFourCycleRestoreSingleGateScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical BigOperators
noncomputable section

def restoreBenchmarkCut (D : ℝ) (r : Option ℝ) : ℝ :=
  match r with
  | none=>1
  | some u=>benchmark D u

/-- The exact positive support of a threshold probe is four rim labels
    plus one physical chord. Slots not selected are multiplicative 1,
    not an additional random mark. Terminal-selected slots retain Q(1). -/
theorem restore_literal_probe_rebase
    (l J W : Finset (Fin 4)) (hJW : J⊆W) (hWL : W⊆l)
    (ν : RestorePorts→Measure ℝ) (r : RestorePorts→Option ℝ) (u D b ε : ℝ)
    (hD : 0<D) (hb0 : 0≤b) (hb : b≤2*benchmark D 1) (hε : 0≤ε) (hεs : ε≤1/10)
    (hS : ∀ i : Fin 4,r (.inl i)≠none↔i∈W) (hU : r (.inr ())=some u)
    (hT : ∀ i,∀ t,r i=some t→t∈Icc (0:ℝ) 1)
    (hJ : ∀ i∈J,r (.inl i)=some 1)
    (hCal : ∀ i,∀ t,r i=some t→
      |offLifetimeTail (ν i) t-benchmark D t|≤ε*benchmark D t) :
    b^(4-J.card)*|(∏ i,restoreCutLaw (ν i) (r i))-
      (∏ i,restoreBenchmarkCut D (r i))| ≤
        160*ε*b^(4-l.card)*(benchmark D 1)^l.card*benchmark D u := by
  let f := fun i=>restoreCutLaw (ν i) (r i)
  let g := fun i=>restoreBenchmarkCut D (r i)
  let S := restoreProbeSlots W
  have hSimp {i : RestorePorts} (hi : i∉S) : r i=none := by
    cases i with
    | inl j =>
      by_contra h
      exact hi (mem_insert_of_mem (mem_image.mpr ⟨j,(hS j).mp h,rfl⟩))
    | inr j =>
      cases j
      exact False.elim (hi (mem_insert_self _ _))
  have hF : (∏ i,f i) = ∏ i∈S,f i := by
    symm
    apply Finset.prod_subset (subset_univ S)
    intro i _ hi
    simp only [f,restoreCutLaw,hSimp hi]
  have hG : (∏ i,g i) = ∏ i∈S,g i := by
    symm
    apply Finset.prod_subset (subset_univ S)
    intro i _ hi
    simp only [g,restoreBenchmarkCut,hSimp hi]
  have hRel (i : RestorePorts) : |f i-g i|≤ε*|g i| := by
    cases hi : r i with
    | none => simp [f,g,restoreCutLaw,restoreBenchmarkCut,hi,hε]
    | some t =>
      have h0 := (restore_benchmark_unit_bounded D t hD (hT _ _ hi).1).1
      simpa only [f,g,restoreCutLaw,restoreBenchmarkCut,hi,abs_of_pos h0] using hCal i t hi
  have hRange (i : Fin 4) : 0≤g (.inl i) ∧ g (.inl i)≤1 := by
    cases hi : r (.inl i) with
    | none => simp [g,restoreBenchmarkCut,hi]
    | some t =>
      obtain ⟨h0,h1⟩ := restore_benchmark_unit_bounded D t hD (hT _ _ hi).1
      simpa only [g,restoreBenchmarkCut,hi] using And.intro h0.le h1
  have hCh : 0≤g (.inr ()) ∧ g (.inr ())≤benchmark D u := by
    simp only [g,restoreBenchmarkCut,hU,le_refl,and_true]
    exact (restore_benchmark_unit_bounded D u hD (hT _ _ hU).1).1.le
  have h1 : ∀ i∈J,g (.inl i)≤benchmark D 1 := by
    intro i hi
    simp only [g,restoreBenchmarkCut,hJ i hi,le_refl]
  change b^(4-J.card)*|(∏ i,f i)-(∏ i,g i)|≤_
  rw [hF,hG]
  exact restore_relative_monomial_price W J l hJW (hJW.trans hWL) f g (benchmark D 1) b
    (benchmark D u) ε (benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)).le hb0 hb hε hεs hRange h1 hCh hRel

end
end JSP960.TrueFourCycle

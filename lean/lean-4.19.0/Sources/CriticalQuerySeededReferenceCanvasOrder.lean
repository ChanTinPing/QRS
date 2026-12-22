module

public import CriticalQuerySeededReferenceCanvasKernel
public import CriticalQuerySeededReferenceLegal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem seeded_reference_legal_iff_small_reach {r : ℕ} (roots : List (Fin r)) (hND : roots.Nodup)
    (T W H : ℕ) (hW : r≤W+2) (hHT : H≤T) (x : Finset (Fin r)→Bool) (d : Fin r) :
    nativeCyclicCanonicalForestLegal r W H roots.length
      (referenceGraphReportPath (seededReferenceCountStep univ roots (seededReferenceCapGate T) W) H 0 x) ↔
      (seededReferenceReachSet univ roots.toFinset x).card≤H := by
  refine ⟨?_,seeded_reference_small_reach_legal roots hND T W H hW hHT x d⟩
  intro hw
  obtain ⟨hq,hS⟩ := seeded_reference_legal_is_closed roots hND T W H hW x d hw
  rw [←seeded_reference_completed_exact_reach univ roots (subset_univ _) hND (seededReferenceCapGate T) x H hq]
  exact hS

theorem seeded_reference_physical_canvas_root_order {r : ℕ} (roots roots' : List (Fin r))
    (hND : roots.Nodup) (hND' : roots'.Nodup) (hRoots : roots.toFinset=roots'.toFinset)
    (T W H : ℕ) (hW : r≤W+2) (hHT : H≤T) (x : Finset (Fin r)→Bool) (d : Fin r) :
    seededReferencePhysicalCanvas roots T W H x=seededReferencePhysicalCanvas roots' T W H x := by
  let g := seededReferenceCapGate (V:=Fin r) T
  have h := seeded_reference_legal_iff_small_reach roots hND T W H hW hHT x d
  have h' := seeded_reference_legal_iff_small_reach roots' hND' T W H hW hHT x d
  unfold seededReferencePhysicalCanvas
  dsimp only
  by_cases hSize : (seededReferenceReachSet univ roots.toFinset x).card≤H
  · have hL := h.mpr hSize
    have hR := h'.mpr (hRoots ▸ hSize)
    rw [ite_eq_left hL,ite_eq_left hR]
    have hQ := (seeded_reference_legal_is_closed roots hND T W H hW x d hL).1
    have hQ' := (seeded_reference_legal_is_closed roots' hND' T W H hW x d hR).1
    have he := seeded_reference_completed_footprint_orderless univ roots roots' hRoots (subset_univ _) hND hND'
      g g H H x hQ hQ'
    exact congrArg (fun D=>seededReferenceLabelledFromFound D x) he

  · have hN := fun hh=>hSize (h.mp hh)
    have hN' := fun hh=>hSize (hRoots.symm ▸ h'.mp hh)
    rw [ite_eq_right hN,ite_eq_right hN']

#print axioms seeded_reference_physical_canvas_root_order
end
end JSP960.CriticalQuery.FixedSample

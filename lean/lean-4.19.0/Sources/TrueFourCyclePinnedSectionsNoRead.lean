module

public import TrueFourCycleMixedPhysicalMass
@[expose] public section

/-! An extra pinned core coordinate does not require truncating a
hypothetical branch of the private catalogue. Assign unused physical
keys a dummy free index only for the auxiliary comparison, and prove
the certified real runs never use that dummy. This leaves the entire
private scanner and its cavity calibration unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
variable {Addr : J→Type*} [∀ j,Fintype (Addr j)]

def overwritePinned (key : A↪I) (pins : A→ℝ) (free : freeIndices key→ℝ) (i : I) : ℝ := by
  classical
  exact if h : i∈Set.range key then pins (Classical.choose h) else free ⟨i,h⟩

def freeOrDummy (key : A↪I) (dummy : freeIndices key) (i : I) : freeIndices key := by
  classical
  exact if h : i∈Set.range key then dummy else ⟨i,h⟩

theorem pinned_section_assays_upper
    (key : A↪I) (dummy : freeIndices key) (pins : A→ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : (j : J) → Program (Addr j) ℝ Bool) (physical : (Σ j,Addr j)→I)
    (hMeasure : ∀ j,MeasurableFibers (fun x : Addr j→ℝ => (P j).run x))
    (hMeasFree : ∀ j,MeasurableFibers (fun x : freeIndices key→ℝ =>
      (P j).run (fun c=>x (freeOrDummy key dummy (physical ⟨j,c⟩)))))
    (L : Set (freeIndices key→ℝ))
    (hNec : ∀ x ∈ L,
      certifiedFiber (fun j z=>(P j).run (fun a=>overwritePinned key pins z (physical ⟨j,a⟩))) physical x ∧
      (∀ j a, a∈((P j).run (fun b=>overwritePinned key pins x (physical ⟨j,b⟩))).1 →
        physical ⟨j,a⟩∉Set.range key)) :
    PriorityClockLaw.clockMeasure μ L ≤
      ∏ j, PriorityClockLaw.clockMeasure μ {x : Addr j→ℝ | ((P j).run x).2=true} := by
  classical
  let K := freeIndices key
  let pick : (Σ j,Addr j)→K := fun a=>freeOrDummy key dummy (physical a)
  let run (j : J) (z : K→ℝ) := (P j).run (fun c=>z (pick ⟨j,c⟩))
  let M : Set (K→ℝ) := {z | certifiedFiber run pick z}
  have hM : MeasurableSet M := measurable_certifiedFiber run pick hMeasFree
  have hIncl : L⊆M := by
    intro x hx
    obtain ⟨hC,hPin⟩ := hNec x hx
    let raw (j : J) (_ : Unit) := (P j).run
      (fun c=>overwritePinned key pins x (physical ⟨j,c⟩))
    have hEq (j : J) : run j x = raw j () := by
      apply run_congr_on_reads
      intro c hc
      change x (freeOrDummy key dummy (physical ⟨j,c⟩))=overwritePinned key pins x (physical ⟨j,c⟩)
      have hh := hPin j c hc
      simp [freeOrDummy,overwritePinned,hh]
    have hProj (j : J) : ((raw j ()).1.map (fun c=>(pick ⟨j,c⟩).val)) =
        (raw j ()).1.map (fun c=>physical ⟨j,c⟩) := by
      apply List.map_congr_left
      intro c hc
      have hh := hPin j c hc
      change (freeOrDummy key dummy (physical ⟨j,c⟩)).val=physical ⟨j,c⟩
      have hFree : freeOrDummy key dummy (physical ⟨j,c⟩) = (⟨physical ⟨j,c⟩,hh⟩ : freeIndices key) := by
        exact dite_eq_right hh
      exact congrArg (Subtype.val : freeIndices key → I) hFree
    refine ⟨fun j=>hEq j ▸ hC.1 j,?_,?_⟩
    · intro j
      rw [hEq j]
      have hn := (hProj j).symm ▸ hC.2.1 j
      have hMap : ((raw j ()).1.map (fun c => pick ⟨j,c⟩)).map (Subtype.val : K → I) =
          (raw j ()).1.map (fun c => (pick ⟨j,c⟩).val) := List.map_map
      exact (hMap.symm ▸ hn).of_map _
    · intro j k hne
      rw [hEq j,hEq k]
      apply List.disjoint_left.mpr
      intro u hu hv
      have hj : u.val∈(raw j ()).1.map (fun c=>physical ⟨j,c⟩) := by
        rw [←hProj j]
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
        exact List.mem_map_of_mem ha
      have hk : u.val∈(raw k ()).1.map (fun c=>physical ⟨k,c⟩) := by
        rw [←hProj k]
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact List.mem_map_of_mem ha
      exact List.disjoint_left.mp (hC.2.2 j k hne) hj hk
  let hide : Tape (Σ j,Addr j) K ℝ→K→ℝ := fun x a => x (.inr a)
  have hh : MeasurePreserving hide (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) :=
    clock_marginal_embedding μ ⟨Sum.inr,Sum.inr_injective⟩
  calc
    _ ≤ PriorityClockLaw.clockMeasure μ M := measure_mono hIncl
    _ = PriorityClockLaw.clockMeasure μ (hide ⁻¹' M) := (hh.measure_preimage hM.nullMeasurableSet).symm
    _ ≤ _ := by
      refine fixed_assay_certificate_clock_bound μ P Finset.univ.toList (by simp) pick
        (hide ⁻¹' M) (fun j z=> (hMeasFree j z).preimage hh.measurable) hMeasure
        (fun x hx=>hx.1) (fun x hx=>hx.2)

end
end JSP960.TrueFourCycle


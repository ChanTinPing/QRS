module

public import MetastateSpec
@[expose] public section

/-!
# Exchanging finitely many coordinates of two copies of the disorder

Writing two independent arrays as one array on the doubled index set
makes the exchange of any prescribed coordinates a permutation. This
keeps track of both the new entries and the displaced ones.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal ProbabilityTheory
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def exchange (F : Finset Key) (z : Ω × Ω) : Ω × Ω :=
  (resample F z.1 z.2, resample F z.2 z.1)

theorem exchange_twice (F : Finset Key) (z : Ω × Ω) : exchange F (exchange F z) = z := by
  ext e <;> by_cases h : e ∈ F <;> simp [exchange, resample, h]

theorem continuous_resample (F : Finset Key) :
    Continuous (fun z : Ω × Ω => resample F z.1 z.2) := by
  apply continuous_pi
  intro e
  by_cases h : e ∈ F <;> simp only [resample, h, ↓reduceIte] <;> fun_prop

theorem continuous_exchange (F : Finset Key) : Continuous (exchange F) :=
  (continuous_resample F).prodMk ((continuous_resample F).comp continuous_swap)

private abbrev DoubleKey := Fin 2 × Key

private def perm (F : Finset Key) : DoubleKey ≃ DoubleKey :=
  Equiv.mk (fun z => (if z.2 ∈ F then Equiv.swap 0 1 z.1 else z.1, z.2))
    (fun z => (if z.2 ∈ F then Equiv.swap 0 1 z.1 else z.1, z.2))
    (by rintro ⟨i,e⟩; by_cases h : e ∈ F <;> simp [h])
    (by rintro ⟨i,e⟩; by_cases h : e ∈ F <;> simp [h])

private def two (x : DoubleKey → ℝ) : Ω × Ω :=
  (fun e => x (0,e), fun e => x (1,e))

private theorem two_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving two (Measure.infinitePi fun _ : DoubleKey => ν) ((μ ν).prod (μ ν)) := by
  let h := measurePreserving_piFinTwo (fun _ : Fin 2 => μ ν)
  apply h.comp (f := MeasurableEquiv.curry (Fin 2) Key ℝ)
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : Key) => ν)

theorem exchange_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (F : Finset Key) :
    MeasurePreserving (exchange F) ((μ ν).prod (μ ν)) ((μ ν).prod (μ ν)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (perm F)
  have h : MeasurePreserving e (Measure.infinitePi fun _ : DoubleKey => ν)
      (Measure.infinitePi fun _ : DoubleKey => ν) :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : DoubleKey => ν) (perm F)⟩
  have he (x : DoubleKey → ℝ) (a : DoubleKey) : e x a = x (perm F a) := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (perm F) x ((perm F).symm a)
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  have ht : exchange F ∘ two = two ∘ e := by
    funext x
    ext i <;> by_cases hi : i ∈ F <;>
      simp [Function.comp, exchange, resample, two, he, perm, hi]
  refine ⟨(continuous_exchange F).measurable, ?_⟩
  calc
    _ = Measure.map (exchange F ∘ two) (Measure.infinitePi fun _ : DoubleKey => ν) := by
      rw [← Measure.map_map (continuous_exchange F).measurable (two_preserving ν).measurable,
        (two_preserving ν).map_eq]
    _ = _ := by rw [ht]; exact ((two_preserving ν).comp h).map_eq

end
end FVGibbs.Metastate

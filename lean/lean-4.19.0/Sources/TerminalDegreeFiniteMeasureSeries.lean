module

public import TerminalDegreeMarkedSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
@[expose] public section

/-! A seed-averaged route count is enough. Do not assume the pinned path
budget is small separately for every prescribed seed. -/
namespace JSP960.TerminalDegreeAdaptive
open MeasureTheory Finset JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.OffPathEnvelope
open scoped ENNReal
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω]

theorem degree_measure_cover_real (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset I)
    (A : Set Ω) (Aᵢ : I→Set Ω) (hCover : A⊆⋃ i : S,Aᵢ i.1) :
    (μ A).toReal≤∑ i∈S,(μ (Aᵢ i)).toReal := by
  classical
  have h := (measure_mono (μ:=μ) hCover).trans (measure_iUnion_le (μ:=μ) (fun i : S=>Aᵢ i.1))
  rw [tsum_fintype] at h
  have hfin : (∑ i : S,μ (Aᵢ i.1))≠⊤ := ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top _ _)
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)] at h'
  rw [←Finset.sum_attach S]
  exact h'

theorem degree_seed_averaged_mark_mass
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset I) (hN : S.Nonempty)
    (B : Finset ℕ) (event : I→Set Ω) (bits : I→ℕ→Set Ω)
    (hCover : ∀ s∈S,event s⊆⋃ i : B,bits s i.1)
    (count : I→ℕ→ℕ) (one : ℕ→ℝ)
    (hOne : ∀ s∈S,∀ d∈B,(μ (bits s d)).toReal≤(count s d:ℝ)*one d)
    {A D H : ℝ} (hD : 0<D) (hH : 0≤H) (hH' : H≤2*D) (hA : 0≤A)
    (hSeries : ∀ d∈B,
      ((∑ s∈S,(count s d:ℝ))/(S.card:ℝ))*one d≤A*(scale D)^3*coeff (4*H*timeBudget D) d) :
    (∑ s∈S,(μ (event s)).toReal)/(S.card:ℝ) ≤ A*(scale D)^7 := by
  classical
  have hC : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hN
  calc
    _≤(∑ s∈S,∑ d∈B,(μ (bits s d)).toReal)/(S.card:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun s hs=>degree_measure_cover_real μ B _ _ (hCover s hs))) hC.le
    _≤(∑ s∈S,∑ d∈B,(count s d:ℝ)*one d)/(S.card:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun s hs=>sum_le_sum (fun d hd=>hOne s hs d hd))) hC.le
    _=∑ d∈B,((∑ s∈S,(count s d:ℝ))/(S.card:ℝ))*one d := by
      rw [sum_comm,Finset.sum_div]
      apply sum_congr rfl
      intro d _
      rw [←sum_mul]
      ring
    _≤_ := degree_one_path_factorial_sum B hD hH hH' hA _ hSeries

#print axioms degree_seed_averaged_mark_mass
end
end JSP960.TerminalDegreeAdaptive

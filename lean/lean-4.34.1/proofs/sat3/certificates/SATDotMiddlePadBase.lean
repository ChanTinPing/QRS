module

public import SATDotJointCompactSelected
public import SATDotJointCompactWeights
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.GeomSum
@[expose] public section

/-! Rounded extra Gram baseline: 16 small strips of 84 terms each.
No additional SAT channel coordinates are introduced. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Finset Real
def paddedBetaUnitsAt (S₀ T₀ s t : ℕ) : ℕ :=
  if s<S₀ ∨ t<T₀ then betaUnits s t else 0

abbrev paddedBetaUnits := paddedBetaUnitsAt 16 26

def paddedBeta (s t : ℕ) : ℝ :=
  (paddedBetaUnits s t:ℝ)/10^18

theorem paddedBeta_sound (s t : ℕ) :
    0≤paddedBeta s t ∧ paddedBeta s t≤jointCoeff s t := by
  unfold paddedBeta paddedBetaUnits paddedBetaUnitsAt
  by_cases h : s<16 ∨ t<26
  · simpa only [h,ite_true] using (show 0≤(betaUnits s t:ℝ)/10^18 ∧ (betaUnits s t:ℝ)/10^18≤jointCoeff s t from roundedBeta_sound s t)
  · simp only [h,ite_false,Nat.cast_zero,zero_div,le_refl,true_and]
    exact mul_nonneg (postCoeff_nn s) (halfCoeff_mem t).1

theorem paddedBeta_on_head (s t : ℕ) (ht : t<26) : paddedBeta s t=roundedBeta s t := by
  simp only [paddedBeta,paddedBetaUnitsAt,roundedBeta,Or.inr ht,ite_true]

def paddedBaseline (oldUnits : ℕ→ℕ) : ℕ :=
  ∑ s∈range 96, ∑ t∈range 110, paddedBetaUnits s t * (oldUnits (s+2+t))^2

theorem paddedBaseline_cast (oldUnits : ℕ→ℕ) :
    (∑ s∈range 96, ∑ t∈range 110, paddedBeta s t*((oldUnits (s+2+t):ℝ)/10^10)^2) =
      (paddedBaseline oldUnits:ℝ)/10^38 := by
  unfold paddedBaseline
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro s _
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  unfold paddedBeta
  norm_num
  ring


def padRowAt (oldUnits : ℕ→ℕ) (T₀ T s : ℕ) : ℕ :=
  ∑ t∈Ico T₀ T, betaUnits s t*(oldUnits (s+2+t))^2

abbrev padRow (oldUnits : ℕ→ℕ) := padRowAt oldUnits 26 110

theorem paddedBaseline_split_general (oldUnits : ℕ→ℕ) {S₀ S T₀ T : ℕ}
    (hs : S₀≤S) (ht : T₀≤T) :
    (∑ s∈range S, ∑ t∈range T, paddedBetaUnitsAt S₀ T₀ s t*(oldUnits (s+2+t))^2) =
      (∑ s∈range S, ∑ t∈range T₀,betaUnits s t*(oldUnits (s+2+t))^2) +
        ∑ s∈range S₀,padRowAt oldUnits T₀ T s := by
  have h (s : ℕ) :
      (∑ t∈range T, paddedBetaUnitsAt S₀ T₀ s t*(oldUnits (s+2+t))^2) =
        (∑ t∈range T₀,betaUnits s t*(oldUnits (s+2+t))^2) +
          (if s<S₀ then padRowAt oldUnits T₀ T s else 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ ht]
    congr 1
    · apply sum_congr rfl
      intro t hT
      rw [paddedBetaUnitsAt,ite_eq_left (Or.inr (mem_range.mp hT))]
    · by_cases hS : s<S₀
      · rw [ite_eq_left hS]
        unfold padRowAt
        apply sum_congr rfl
        intro t _
        rw [paddedBetaUnitsAt,ite_eq_left (Or.inl hS)]
      · rw [ite_eq_right hS]
        apply sum_eq_zero
        intro t hT
        rw [paddedBetaUnitsAt,ite_eq_right (not_or_intro hS (not_lt_of_ge (mem_Ico.mp hT).1)),zero_mul]
  have hc : (range S).filter (fun s=>s<S₀) = range S₀ := by
    ext s
    simp only [mem_filter,mem_range]
    omega
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,hc]

theorem paddedBaseline_split (oldUnits : ℕ→ℕ) :
    paddedBaseline oldUnits =
      roundedBaseline oldUnits + ∑ s∈range 16, padRow oldUnits s :=
  paddedBaseline_split_general oldUnits (show 16≤96 by decide) (show 26≤110 by decide)

end Response.SATSign.DotMoment

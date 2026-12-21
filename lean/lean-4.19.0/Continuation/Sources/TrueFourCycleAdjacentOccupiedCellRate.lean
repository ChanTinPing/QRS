module

-- Uncompiled finite expected bound, with cutoff failures paid on the original law.
public import TrueFourCycleHigherOffBinPaymentRate
public import TrueFourCycleAdjacentOneExcessDensityRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.PrefixMixture
open MeasureTheory Set Finset JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section

theorem adjacent_occupied_paid_one_cell_rate {H : Type*} {X : H→Type*}
    [∀ h,MeasurableSpace (X h)] (D : OutcomeLaw H)
    (clock : ∀ h,Measure (X h)) (excess rawBad : ∀ h,Set (X h))
    (keep : H→Bool) (q f : H→ℝ) (n p : ℝ) (r ell : ℕ)
    (hn : 1≤n) (hp : 0≤p ∧ p≤n^(-49/100:ℝ)) (hCount : 5≤r+ell)
    (hQH : ∀ w∈D.outcomes,keep w=true→0≤q w ∧ q w≤n^(-49/100:ℝ))
    (hPoint : ∀ w∈D.outcomes,keep w=true→
      |f w|≤q w^ell*((clock w (excess w)).toReal+(clock w (rawBad w)).toReal))
    (hEx : mixedClockMass D clock excess≤n^(113/100:ℝ)*p^(r+3))
    (hRaw : mixedClockMass D clock rawBad≤n^(-10:ℝ)) :
    mean D (fun w=>if keep w then |f w| else 0)≤2*n^(-279/100:ℝ) := by
  let Q := n^(-49/100:ℝ)
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ1 : Q≤1 := by
    dsimp [Q]
    rw [←Real.rpow_zero n]
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num
  apply (higher_off_accepted_paid_one_cell D clock excess rawBad keep q f Q ell
    hQ0 hQH hPoint).trans
  rw [mul_add]
  have hMain := adjacent_first_excess_fixed_cell_power_budget hn hp
    (show 0≤Q ∧ Q≤n^(-49/100:ℝ) from ⟨hQ0,le_rfl⟩) hCount hEx
  have hSide : Q^ell*mixedClockMass D clock rawBad≤n^(-279/100:ℝ) := by
    calc
      _ ≤ Q^ell*n^(-10:ℝ) := mul_le_mul_of_nonneg_left hRaw (pow_nonneg hQ0 _)
      _ ≤ 1*n^(-10:ℝ) :=
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ hQ0 hQ1 ell) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        apply Real.rpow_le_rpow_of_exponent_le hn
        norm_num
  nlinarith only [hMain,hSide]

#print axioms adjacent_occupied_paid_one_cell_rate
end
end JSP960.TrueFourCycle

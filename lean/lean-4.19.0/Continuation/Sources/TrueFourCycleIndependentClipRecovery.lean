module

public import TrueFourCycleIndependentDebtEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Clip the uncentered marginal, before subtracting physical density. -/
theorem clipped_centered_envelope (m p U : ℝ)
    (hm : 0≤m) (hp : 0≤p) (hU : 0≤U) :
    |min m U-p|≤max p U := by
  apply abs_le.mpr
  constructor
  · have hl : p≤max p U := le_max_left _ _
    have hm' : 0≤min m U := le_min hm hU
    linarith
  · have hR : min m U≤max p U := (min_le_right _ _).trans (le_max_right _ _)
    linarith

/-- Any common calibrated lower reference pays the clipping debt.
In particular an incident gate applied last cannot add to this debt:
one may choose a raw upper proxy formed before that gate is added. -/
theorem clipped_marginal_error_le_reference
    (m proxy base U : ℝ) (hm : m≤proxy) (hb : base≤U) :
    |m-min m U|≤|proxy-base| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  rcases le_total m U with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    exact (sub_le_sub hm hb).trans (le_abs_self _)

theorem clipping_rim_four_original_le
    (m z U p L d : Fin 4 → ℝ)
    (hm : ∀ j,0≤m j) (hU : ∀ j,0≤U j)
    (hp : ∀ j,0≤p j) (hL : ∀ j,max (p j) (max (m j) (z j))≤L j)
    (hZU : ∀ j,z j≤U j) (hbudget : ∀ j,|m j-z j|≤d j) :
    |(∏ j,(m j-p j))-(∏ j,(min (m j) (U j)-p j))|≤
      d 0*L 1*L 2*L 3+L 0*d 1*L 2*L 3+
      L 0*L 1*d 2*L 3+L 0*L 1*L 2*d 3 := by
  have ht {a b l : ℝ} (ha : 0≤a) (hb : 0≤b) (hal : a≤l) (hbl : b≤l) : |a-b|≤l := by
    apply abs_le.mpr
    constructor <;> linarith
  apply independent_rim_fin_four_telescope
  · intro j
    exact ht (hm j) (hp j)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hL j)))
      ((le_max_left _ _).trans (hL j))
  · intro j
    exact ht (le_min (hm j) (hU j)) (hp j)
      ((min_le_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hL j))))
      ((le_max_left _ _).trans (hL j))
  · intro j
    have he : m j-p j-(min (m j) (U j)-p j)=m j-min (m j) (U j) := by ring
    rw [he]
    exact (clipped_marginal_error_le_reference _ _ _ _ le_rfl (hZU j)).trans (hbudget j)

end
end JSP960.TrueFourCycle

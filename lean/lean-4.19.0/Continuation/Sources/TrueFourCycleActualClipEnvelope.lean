module

public import TrueFourCycleIndependentDebtEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- The only clip payments are the measured exceptional part of the all-off
single root and the nonincident changes before the incident gate. The latter
gate is inserted last and has the correct one-sided monotonicity. -/
theorem incident_last_actual_clip_cost
    (m before allOff clean dirty nonincident U : ℝ)
    (hIncident : m≤before) (hNonincident : before≤allOff+nonincident)
    (hAllOff : allOff≤clean+dirty) (hClean : clean≤U)
    (hDirty : 0≤dirty) (hNon : 0≤nonincident) :
    |m-min m U|≤dirty+nonincident := by
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  rcases le_total m U with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- In the annealed four-root sum, absent rims contribute exactly p, not 1,
and have no clipping debt. No global good-population marginal filtering. -/
theorem live_rim_clipping_product
    (m U : Fin 4→ℝ) (live : Fin 4→Bool) (p : ℝ)
    (e : Fin 4→ℝ) (hp : 0≤p) (hp₁ : p≤1)
    (hm : ∀ j,0≤m j ∧ m j≤1) (hU : ∀ j,0≤U j)
    (hAbsent : ∀ j,live j=false → m j=0)
    (hClip : ∀ j,live j=true → |m j-min (m j) (U j)|≤e j) :
    let L := fun j=>if live j then (1:ℝ) else p
    let E := fun j=>if live j then e j else 0
    |(∏ j,(m j-p))-(∏ j,(min (m j) (U j)-p))|≤
      E 0*L 1*L 2*L 3+L 0*E 1*L 2*L 3+
      L 0*L 1*E 2*L 3+L 0*L 1*L 2*E 3 := by
  intro L E
  apply independent_rim_fin_four_telescope
  · intro j
    cases hj : live j
    · simp [L,hj,hAbsent j hj,abs_of_nonneg hp]
    · rw [show L j=1 by simp [L,hj],abs_le]
      constructor <;> linarith [(hm j).1,(hm j).2]
  · intro j
    cases hj : live j
    · simp [L,hj,hAbsent j hj,min_eq_left (hU j),abs_of_nonneg hp]
    · rw [show L j=1 by simp [L,hj],abs_le]
      have h₀ : 0≤min (m j) (U j) := le_min (hm j).1 (hU j)
      have h₁ : min (m j) (U j)≤1 := (min_le_left _ _).trans (hm j).2
      constructor <;> linarith
  · intro j
    have he : m j-p-(min (m j) (U j)-p)=m j-min (m j) (U j) := by ring
    rw [he]
    cases hj : live j
    · simp [E,hj,hAbsent j hj,min_eq_left (hU j)]
    · simpa [E,hj] using hClip j hj

end
end JSP960.TrueFourCycle

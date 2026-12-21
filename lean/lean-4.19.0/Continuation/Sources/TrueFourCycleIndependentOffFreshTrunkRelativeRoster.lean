module

public import TrueFourCycleIndependentOffFreshActualExhaustPortSuffix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Multiplicative row errors for the actual terminal-prefix
branching roster, with one final non-branching positive clock.
All constraints on inherited and excluded labels can vary with
the current state. The count is for a disjoint child expansion. -/
theorem off_fresh_trunk_count_interval
    (h δ : ℝ) (hh : 0<h) (hδ : 0≤δ) (hδ1 : δ≤1)
    (counts : ℕ→ℝ) (hInit : counts 0=1)
    (hStep : ∀ j, 2*h*(1-δ)*counts j≤counts (j+1) ∧
      counts (j+1)≤2*h*(1+δ)*counts j)
    (j : ℕ) :
    (2*h)^j*(1-δ)^j≤counts j ∧ counts j≤(2*h)^j*(1+δ)^j := by
  induction j with
  | zero => simp [hInit]
  | succ j ih =>
    obtain ⟨hLo,hHi⟩ := hStep j
    have hl : 0≤2*h*(1-δ) := mul_nonneg (by positivity) (sub_nonneg.mpr hδ1)
    have hu : 0≤2*h*(1+δ) := by positivity
    constructor
    · refine le_trans ?_ hLo
      calc
        _ = (2*h*(1-δ))*((2*h)^j*(1-δ)^j) := by rw [pow_succ,pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih.1 hl
    · refine hHi.trans ?_
      calc
        _ ≤ (2*h*(1+δ))*((2*h)^j*(1+δ)^j) := mul_le_mul_of_nonneg_left ih.2 hu
        _ = _ := by rw [pow_succ (2*h),pow_succ (1+δ)]; ring

theorem off_fresh_completed_nonempty_trunk_interval
    (h δ : ℝ) (hh : 0<h) (hδ : 0≤δ) (hδ1 : δ≤1)
    (counts : ℕ→ℝ) (hInit : counts 0=1)
    (hStep : ∀ j, 2*h*(1-δ)*counts j≤counts (j+1) ∧
      counts (j+1)≤2*h*(1+δ)*counts j)
    (j : ℕ) (terminal : ℝ)
    (ht : h*(1-δ)*counts j≤terminal ∧ terminal≤h*(1+δ)*counts j) :
    2^j*h^(j+1)*(1-δ)^(j+1)≤terminal ∧ terminal≤2^j*h^(j+1)*(1+δ)^(j+1) := by
  have hB := off_fresh_trunk_count_interval h δ hh hδ hδ1 counts hInit hStep j
  have h0 : 0≤h*(1-δ) := mul_nonneg hh.le (sub_nonneg.mpr hδ1)
  have h1 : 0≤h*(1+δ) := by positivity
  constructor
  · calc
      _ = (h*(1-δ))*((2*h)^j*(1-δ)^j) := by rw [mul_pow (2:ℝ) h,pow_succ h,pow_succ (1-δ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB.1 h0
      _ ≤ _ := ht.1
  · calc
      _ ≤ _ := ht.2
      _ ≤ (h*(1+δ))*((2*h)^j*(1+δ)^j) := mul_le_mul_of_nonneg_left hB.2 h1
      _ = _ := by rw [mul_pow (2:ℝ) h,pow_succ h,pow_succ (1+δ)]; ring

#print axioms off_fresh_completed_nonempty_trunk_interval
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

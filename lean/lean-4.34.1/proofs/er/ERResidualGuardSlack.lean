module

public import ERResidualPinEdit
public import ERReportGuardRoomJoin
@[expose] public section

/-! Feasibility and slack for every guarded nominal short stage. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

open Response.SATGraph.Pairing Response.Observation
variable [Nonempty A] {l k : ℕ} {d : ℝ}


omit [Nonempty A] in
theorem guard_slack (l t : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∀ᶠ i in atTop, ∀ {Z₀ Y S : Type} [Fintype Z₀] [Fintype S]
      {m h : ℕ} {rev : A → A} (_b : SingleStage rev Z₀ Y S (m+t) h (reserveSlots l i))
      (R : Finset S) (r : S) (_hr : r ∈ R) (_e : Fin t ≃ SiblingSlots R r),
      (t:ℝ)+2*(radius i+(t+1:ℕ)) ≤ ((Fintype.card (OldSlots R):ℝ)-((2*m:ℕ):ℝ))*p₀ := by
  filter_upwards [actual_late_old_budget l t hp hp₁] with i h
  intro Z₀ Y S _ _ m h' rev b R r hr e
  have hs := b.size
  have hc := old_physical_card R r hr e
  have ht : (t:ℝ) ≤ ((actualOldFloor l p₀ i + t:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.le_add_left _ _)
  refine (add_le_add ht le_rfl).trans ((h t le_rfl).2.1.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [le_sub_iff_add_le,← Nat.cast_add]
  exact Nat.cast_le.mpr (by have he := reserve_after_cut l i t; have hb := B_pos l; omega)

#print axioms guard_slack
end Response.ERLower.Macro

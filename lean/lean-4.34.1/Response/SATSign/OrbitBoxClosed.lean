module

public import Response.SATSign.ActualOrbit
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

namespace Response.SATSign
open Filter Set Finset
open Response.ER (Law)
open Response.SATModel (moment invMoment continuous_moment power_budget)
open scoped Topology

/-- The inverse budget is a closed weak condition, including the exclusion
of an atom at one. Testing only the totalized inverse would be incorrect. -/
theorem isClosed_regular_cap (C : ℝ) :
    IsClosed {ρ : Law | Response.SAT.Regular ρ ∧ invMoment ρ ≤ C} := by
  have he : {ρ : Law | Response.SAT.Regular ρ ∧ invMoment ρ ≤ C} =
      ⋂ n : ℕ, {ρ : Law | ∑ j ∈ range n,moment ρ j ≤ C} := by
    ext ρ
    simpa only [mem_iInter,mem_ofPred_eq] using (power_budget (P:=ρ) (C:=C)).symm
  rw [he]
  exact isClosed_iInter fun n => isClosed_le
    (continuous_finsetSum _ (fun j _ => continuous_moment j)) continuous_const

theorem isClosed_orbit_limits : IsClosed {ρ : Law | InOrbitLimits ρ} := by
  have he : {ρ : Law | InOrbitLimits ρ} =
      ⋂ s : {s // s∈orbitLimits}, {ρ : Law | s.val.2.Holds orbitScale (moment ρ s.val.1)} := by
    ext ρ
    simp only [InOrbitLimits,mem_ofPred_eq,mem_iInter]
    constructor
    · intro h s
      exact h s.val s.property
    · intro h s hs
      exact h ⟨s,hs⟩
  rw [he]
  exact isClosed_iInter fun s =>
    isClosed_Icc.preimage (continuous_const.mul (continuous_moment s.val.1))

theorem isClosed_regular_box (C : ℝ) :
    IsClosed {ρ : Law | InOrbitLimits ρ ∧ Response.SAT.Regular ρ ∧ invMoment ρ ≤ C} :=
  isClosed_orbit_limits.inter (isClosed_regular_cap C)

theorem isCompact_regular_box (C : ℝ) :
    IsCompact {ρ : Law | InOrbitLimits ρ ∧ Response.SAT.Regular ρ ∧ invMoment ρ ≤ C} :=
  (isClosed_regular_box C).isCompact

/-- Pass both the moment box and the inverse budget through any weak limit;
the sequence need not be the particular selected orbit. -/
theorem regular_box_weak {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Law} {ρ : Law} {C : ℝ}
    (hf : Tendsto f l (𝓝 ρ))
    (hb : ∀ᶠ i in l, InOrbitLimits (f i) ∧ Response.SAT.Regular (f i) ∧ invMoment (f i) ≤ C) :
    InOrbitLimits ρ ∧ Response.SAT.Regular ρ ∧ invMoment ρ ≤ C :=
  (isClosed_regular_box C).mem_of_tendsto hf hb

end Response.SATSign

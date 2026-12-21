module

public import SATEnergyFixedWindowDraw
public import SATEnergyFiniteWordInventoryRound
@[expose] public section

/-! For a bounded word law the socket marginal is finite. A live marked
address is necessarily over a supported word, and carries the chosen
label at the indicated position. No common support on dead colours. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge.WindowTrace

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]

theorem sockets_finite (μ : Measure (CountedReport X)) [IsFiniteMeasure μ] (D : ℕ)
    (hD : ∀ᵐ w ∂μ, w.1 ≤ D) : IsFiniteMeasure (wordSocketLaw μ) := by
  constructor
  rw [← (wordSocketLaw μ).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ,
    tsum_fintype, Set.indicator_univ]
  refine lt_of_le_of_ne le_top (ENNReal.sum_ne_top.2 fun a _ => ?_)
  rw [finiteWord_socket_equation μ D hD a]
  exact ENNReal.sum_ne_top.2 fun w _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.natCast_ne_top _)

theorem live_read {μ : Measure (CountedReport X)} {a : X} (hn : wordSocketLaw μ {a} ≠ 0)
    {p : AtWordPort X} (hp : 0 < (markContinuation μ a).real {p})
    {B : CountedReport X → Prop} (hB : ∀ᵐ w ∂μ, B w) :
    B p.1 ∧ p.1.2 p.2 = a := by
  rw [Measure.real,markContinuation_mass μ a hn] at hp
  split_ifs at hp with h
  · refine ⟨?_,h⟩
    by_contra hb
    have h0 : μ {p.1} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hb) (ae_iff.mp hB)
    simp [h0] at hp
  · simp at hp

#print axioms sockets_finite
#print axioms live_read
end Response.SATModel.EnergyBridge.WindowTrace

module

public import SATEnergyFactoryRootRepair
@[expose] public section

/-!
# Extra clock marks cost no change to the true factory law

The actual visible optimum does not depend on the private label bank.
We may draw finitely many independent proposal/tie/fallback bits
conditional on the original word tape, then test one shared assignment.
This adds no assumptions to the fixed-channel score of that factory.
-/
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (PhysicalM F t)]
variable {Y : Type} [Fintype Y]
variable (L : FactoryPhysical F t → Probe.Law Y)
variable (hard : Y → FactoryPhysical F t → Fin (PhysicalN F t) → Option Bool)
variable (row : Y → FactoryPhysical F t → Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
variable (fallback : Y → FactoryPhysical F t → Assignment (PhysicalN F t))

def randomCappedRootFailure (caps : List ℕ) : ℝ :=
  Probe.avg (factoryPhysicalLaw F t) (fun w => Probe.avg (L w) (fun y =>
    Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t (hard y) (row y) (fallback y) caps w)))

theorem actual_repairs_le_randomized_root_failure (caps : List ℕ) :
    F.repairs t ≤ F.ratio t * randomCappedRootFailure F t L hard row fallback caps := by
  let M := (PhysicalM F t : ℝ)
  let K (w : FactoryPhysical F t) (y : Y) :=
    Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t (hard y) (row y) (fallback y) caps w)
  have key (w : FactoryPhysical F t) (y : Y) : (factoryOpenOpt F t w:ℝ) ≤ M*K w y := by
    let W := factoryWithClock F t w (hard y w) (row y w) (fallback y w)
    have h := openOpt_le (physicalInventory F t w) (factoryPhysicalOpen F t w) (W.assign caps)
    rw [visible_eq_capped_active] at h
    unfold K factoryRootFailure
    rw [uniform_indicator_mass,Fintype.card_fin]
    unfold M
    rw [mul_div_cancel₀]
    · exact Nat.cast_le.mpr h
    · exact Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm (w : FactoryPhysical F t) : (factoryOpenOpt F t w:ℝ) ≤ M*Probe.avg (L w) (K w) := by
    have h := Probe.mono (L w) (key w)
    rwa [Probe.avg_const,Probe.scale] at h
  have h := Probe.mono (factoryPhysicalLaw F t) hm
  rw [Probe.scale] at h
  rw [actual_repairs_eq_average]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  unfold PaperFactory.ratio randomCappedRootFailure
  change (M*_) / (PhysicalN F t : ℝ) = M / (PhysicalN F t : ℝ) * _
  ring

#print axioms actual_repairs_le_randomized_root_failure
end Response.SATModel.EnergyBridge

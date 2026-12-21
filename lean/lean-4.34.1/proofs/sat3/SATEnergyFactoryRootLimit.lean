module

public import SATEnergyFactoryNominalRoot
public import SATEnergyExpectedRootBill
@[expose] public section

/-! Fixed factory, fixed radius: the actual ordinary uniform-root report tends
to the ideal finite word reader. This is only the first of the two limits;
the ideal word reader is not identified with the true planted tree here. -/
-- The physical factory uses fixed powers up to 400.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical Topology
open Filter Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} (F : PaperFactory α) {Ptype : ℕ} (v : Inventory Ptype F.u)
variable (L d : ℕ) (f : F.X → Fin F.u → EncodedEvents (NominalEvent F.X F.u) L → ℝ)

def factoryActualRootProbe (t : ℕ) : ℝ :=
  if ht : 0<t then
    letI : NeZero (t^400) := ⟨pow_ne_zero _ (Nat.ne_of_gt ht)⟩
    letI : NeZero (t^400*F.u) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    Probe.avg (factoryPhysicalLaw F t) (fun w =>
      Probe.avg (Probe.uniform (Fin (t^400*F.u))) (fun j =>
        let z : Fin (t^400)×Fin F.u := finProdFinEquiv.symm j
        let q := macroClauseRoot v z.1 z.2 d
        let dummy : MacroSocket (t^400) F.u := Sum.inl (z.1,finProdFinEquiv (z.2,0))
        let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
        f (w.1.1 z.1) z.2 (observeNominalReport v w.1.1 L q (physicalTrace L next L w.2)))) else 0

def factoryIdealRootProbe : ℝ :=
  letI : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  Probe.avg F.sampler.q (fun x => Probe.avg (Probe.uniform (Fin F.u)) (fun j =>
    replacementRun (idealNominalTransition F.sampler v L (nominalClauseRoot x j d))
      (f x j) L (encodeEvents L [])))

set_option maxHeartbeats 1800000 in
theorem factoryActualRootProbe_tendsto
    (h0 : ∀ x j a,0≤f x j a) (h1 : ∀ x j a,f x j a≤1) :
    Tendsto (factoryActualRootProbe F v L d f) atTop (𝓝 (factoryIdealRootProbe F v L d f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hg := ((boundedRootReadRate_zero L (max 3 (F.u*3)) (factoryRootMarkConstant F)).const_mul (L:ℝ)).add
    (factory_actual_band_vanishes F)
  simp only [mul_zero,add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun t => abs_nonneg _)) ?_
  filter_upwards [Garden.Window.ample F.sampler,eventually_ge_atTop (2+2*L)] with t W ht
  have ht' : 0<t := by omega
  let _ : NeZero (t^400) := ⟨pow_ne_zero _ (Nat.ne_of_gt ht')⟩
  have h := factoryRoot_nominal_average F t W v L d ht f h0 h1
  have hb := add_le_add_left
    (mul_le_mul_of_nonneg_left (factoryRootBill_expected F t L) (Nat.cast_nonneg L))
    (bad (factoryRawTapeLaw F t) (actualBandTape F t))
  unfold factoryActualRootProbe factoryIdealRootProbe
  rw [dite_eq_left ht']
  exact h.trans hb

#print axioms factoryActualRootProbe_tendsto
end Response.SATModel.EnergyBridge

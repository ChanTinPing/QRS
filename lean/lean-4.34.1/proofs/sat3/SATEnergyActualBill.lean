module

public import SATEnergyPhysicalFactory
public import SATEnergyOpenClock
@[expose] public section

/-!
# Charge repair on the actual, unconditioned PaperFactory law

The good-tape repair can now be fed directly into `F.repairs`. There is
no supplied graph coupling, no change to the public tag law, and no
marked-graph assertion on the exceptional tape branch. Its cost is the
genuine decoder's reject mass times the original clause count.
-/
noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
open Finset Filter Response.ER Response.SATGraph
open Response.SATGraph.Bipartite Response.SATGraph.Slate

variable {α : ℝ}

def factoryOpenOpt (F : PaperFactory α) (t : ℕ) (w : FactoryPhysical F t) : ℕ :=
  openOpt (F.assign t (factoryPhysicalTag F t w)) (factoryPhysicalOpen F t w)

theorem actual_repairs_eq_average (F : PaperFactory α) (t : ℕ) :
    F.repairs t = Probe.avg (factoryPhysicalLaw F t) (fun w => (factoryOpenOpt F t w : ℝ)) /
      population α F.u t := by
  unfold PaperFactory.repairs publicLoss
  rw [← Response.SATGraph.avg_joint (F.tags t) (F.graph t)
    (fun z => (openOpt (F.assign t z.1) z.2 : ℝ))]
  rw [← factoryPhysical_exact]
  simp only [Response.SATGraph.avg_push,factoryOpenOpt]

theorem any_openOpt_le_clauses {n m h : ℕ} (v : Inventory n m) (P : OpenGraph (Ports m) h) :
    openOpt v P ≤ m := by
  refine (openOpt_le v P (fun _ => false)).trans ?_
  unfold Response.SATGraph.visible
  simpa using (Finset.card_le_univ (Finset.univ.filter (fun i : Fin m =>
    ∀ j : Fin 3, ∃ hj : (i,j) ∉ P.1.val, false ≠ ((v (P.2 ⟨(i,j),hj⟩)).2))))

theorem factory_actual_repair_bill (F : PaperFactory α) (t : ℕ) (cost : FactoryPhysical F t → ℕ)
    (hrepair : ∀ w, fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w.1 →
      factoryOpenOpt F t w ≤ cost w) :
    F.repairs t ≤ Probe.avg (factoryPhysicalLaw F t) (fun w => (cost w : ℝ)) / population α F.u t +
      F.ratio t * F.sampler.reject (t^400) (FactoryTapeLength F t) := by
  let fitHere := fun w : FactoryPhysical F t =>
    fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w.1
  let μ := factoryPhysicalLaw F t
  let M := (t^400 * F.u : ℕ)
  let N := population α F.u t
  have h : Probe.avg μ (fun w => (factoryOpenOpt F t w : ℝ)) ≤
      Probe.avg μ (fun w => (cost w : ℝ) + (M : ℝ) * (if fitHere w then 0 else 1)) := by
    apply Probe.mono
    intro w
    by_cases hw : fitHere w
    · simp only [hw,ite_true,mul_zero,add_zero]
      exact_mod_cast hrepair w hw
    · simp only [hw,ite_false,mul_one]
      exact (Nat.cast_le.mpr (any_openOpt_le_clauses _ _)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [Probe.add, Probe.scale] at h
  rw [show Probe.avg μ (fun w => (if fitHere w then 0 else 1:ℝ)) =
      F.sampler.reject (t^400) (FactoryTapeLength F t) from factoryPhysical_reject F t] at h
  rw [actual_repairs_eq_average]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg N)).trans_eq ?_
  unfold PaperFactory.ratio
  rw [add_div]
  ring

theorem factory_actual_repairs_zero (F : PaperFactory α) (hα : 0 < α)
    (cost : ∀ t, FactoryPhysical F t → ℕ)
    (hrepair : ∀ t w, fit (book (n := t^400) F.sampler.left)
        (book (n := t^400) F.sampler.right) w.1 →
      factoryOpenOpt F t w ≤ cost t w)
    (hcost : Tendsto (fun t => Probe.avg (factoryPhysicalLaw F t) (fun w => (cost t w : ℝ)) /
      population α F.u t) atTop (𝓝 0))
    (hreject : Tendsto (fun t => F.sampler.reject (t^400) (FactoryTapeLength F t)) atTop (𝓝 0)) :
    Tendsto F.repairs atTop (𝓝 0) := by
  have hu := hcost.add ((F.density hα).mul hreject)
  simp only [mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun t => by
      rw [actual_repairs_eq_average]
      exact div_nonneg (Probe.nonneg _ (fun _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (fun t => factory_actual_repair_bill F t (cost t) (hrepair t))


/-- The exact existing factory window already supplies a vanishing bound
for the genuine exceptional tape event. No empirical graph assumption
is used to remove this term. -/
theorem actual_factory_reject_zero (F : PaperFactory α) :
    Tendsto (fun t => F.sampler.reject (t^400) (FactoryTapeLength F t)) atTop (𝓝 0) := by
  have hu := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo : ∀ᶠ t : ℕ in atTop, 0 ≤ F.sampler.reject (t^400) (FactoryTapeLength F t) :=
    (Garden.Window.ample F.sampler).mono fun t W => by
      unfold Garden.Window.Natural at W
      let _ : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) W.big⟩
      exact W.terminal.nn
  have hhi : ∀ᶠ t : ℕ in atTop, F.sampler.reject (t^400) (FactoryTapeLength F t) ≤ (t:ℝ)⁻¹ :=
    (Garden.Window.ample F.sampler).mono fun t W => by
      unfold Garden.Window.Natural at W
      let _ : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) W.big⟩
      refine W.terminal.bound.trans ?_
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ (by linarith [W.big]) (by decide : (-996:ℤ) ≤ -1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu hlo hhi

theorem factory_actual_repairs_of_fitted_bill (F : PaperFactory α) (hα : 0 < α)
    (cost : ∀ t, FactoryPhysical F t → ℕ)
    (hrepair : ∀ t w, fit (book (n := t^400) F.sampler.left)
        (book (n := t^400) F.sampler.right) w.1 →
      factoryOpenOpt F t w ≤ cost t w)
    (hcost : Tendsto (fun t => Probe.avg (factoryPhysicalLaw F t) (fun w => (cost t w : ℝ)) /
      population α F.u t) atTop (𝓝 0)) :
    Tendsto F.repairs atTop (𝓝 0) :=
  factory_actual_repairs_zero F hα cost hrepair hcost (actual_factory_reject_zero F)

#print axioms actual_factory_reject_zero
#print axioms factory_actual_repairs_of_fitted_bill

#print axioms actual_repairs_eq_average
#print axioms factory_actual_repair_bill
#print axioms factory_actual_repairs_zero
end Response.SATModel.EnergyBridge

module

public import SATEnergyFactoryNominalCompare
@[expose] public section

/-! Spend the ordinary tape's histogram error only after the adaptive root read.
Both color families use the actual prescribed macro marginal, so the expected
denominator cost does not depend on the observed queue. -/
-- The physical factory uses fixed powers up to 400.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (t^400)]

def factoryRootMarkConstant : ℝ :=
  2*∑ a : F.A, (Fintype.card (F.X×Fin (F.u*3)):ℝ)/F.sampler.p.w a

omit [NeZero (t^400)] in
theorem factoryRaw_eq_actual_avg (f : FactoryRawTape F t → ℝ) :
    Probe.avg (factoryRawTapeLaw F t) f = Probe.avg (factoryPhysicalLaw F t) (fun w => f w.1) := by
  unfold factoryPhysicalLaw physicalBaseLaw factoryRawTapeLaw
  rw [avg_stacked]
  simp only [Probe.avg_const]

set_option maxHeartbeats 1700000 in
theorem factoryRootBill_expected (L : ℕ) :
    Probe.avg (factoryRawTapeLaw F t) (factoryRootBill F t L) ≤
      boundedRootReadRate t L (max 3 (F.u*3)) (factoryRootMarkConstant F) := by
  let _ : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let q := rawMacroPositionLaw (b:=F.u*3) F.sampler.q
  let cL := fun z : F.X×Fin (F.u*3) => F.sampler.left z.1 z.2
  let cR := fun z : F.X×Fin (F.u*3) => F.sampler.right z.1 z.2
  let emp := fun z : FactoryRawTape F t => empiricalMacroMarkLaw (t^400)
    (fun x (i : Fin (F.u*3)) => (x,i)) z.1
  let h := fun a : F.A => (Fintype.card (F.X×Fin (F.u*3)):ℝ)/F.sampler.p.w a
  have hcL := gardenPosition_left_colors F.sampler
  have hcR := gardenPosition_right_colors F.sampler
  have hb (c : F.X×Fin (F.u*3) → F.A) (hc : Response.SATGraph.push q c=F.sampler.p) :
      Probe.avg (factoryRawTapeLaw F t) (fun z => colorMarkBudget c (emp z) q) ≤
        (∑ a,h a)/Real.sqrt ((t:ℝ)^400) := by
    rw [factoryRaw_eq_actual_avg]
    have H := factoryAdaptiveColorBudget c F t (fun x (i : Fin (F.u*3)) => (x,i))
    dsimp only at H
    change Probe.avg (factoryPhysicalLaw F t) (fun w => colorMarkBudget c (emp w.1) q) ≤
      (∑ a, if 0<(Response.SATGraph.push q c).w a then
        ((Fintype.card (F.X×Fin (F.u*3)):ℝ)/√((t^400:ℕ):ℝ))/(Response.SATGraph.push q c).w a else 0) at H
    rw [hc] at H
    simp only [ite_eq_left (F.sampler.hp _),Nat.cast_pow] at H
    refine H.trans_eq ?_
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    exact div_right_comm _ _ _
  unfold factoryRootBill
  simp only [Probe.add,Probe.avg_const,boundedRootReadRate,factoryRootMarkConstant]
  have hsum := add_le_add (hb cR hcR) (hb cL hcL)
  rw [show 2*L+1=1+2*L by omega]
  refine add_le_add_right (hsum.trans_eq ?_) _
  ring

#print axioms factoryRootBill_expected
end Response.SATModel.EnergyBridge

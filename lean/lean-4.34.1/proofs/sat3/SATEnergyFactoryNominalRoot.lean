module

public import SATEnergyFactoryNominalCompare
public import SATEnergyRootAverage
public import SATEnergyNominalRootStart
@[expose] public section

/-! Unconditioned root comparison for the true ordinary factory.
All multiple reads on one matching use one common marked transcript. -/
-- The physical factory uses fixed powers up to 400.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (t^400)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem factoryRoot_nominal_average (W : Garden.Window.Natural F.sampler t)
    {Ptype : ℕ} (v : Inventory Ptype F.u) (L d : ℕ) (ht : 2+2*L≤t)
    (f : F.X → Fin F.u → EncodedEvents (NominalEvent F.X F.u) L → ℝ)
    (h0 : ∀ x j a,0≤f x j a) (h1 : ∀ x j a,f x j a≤1) :
    letI : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
    letI : NeZero (t^400*F.u) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    let I := Fin (t^400*F.u)
    let c := fun i : I => (finProdFinEquiv.symm i : Fin (t^400)×Fin F.u)
    let r := fun w : FactoryPhysical F t => fun i : I =>
      let j := c i
      let q := macroClauseRoot v j.1 j.2 d
      let dummy : MacroSocket (t^400) F.u := Sum.inl (j.1,finProdFinEquiv (j.2,0))
      let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      f (w.1.1 j.1) j.2 (observeNominalReport v w.1.1 L q (physicalTrace L next L w.2))
    let target := fun x j => replacementRun (idealNominalTransition F.sampler v L (nominalClauseRoot x j d))
      (f x j) L (encodeEvents L [])
    |Probe.avg (factoryPhysicalLaw F t) (fun w => Probe.avg (Probe.uniform I) (r w)) -
      Probe.avg F.sampler.q (fun x => Probe.avg (Probe.uniform (Fin F.u)) (target x))| ≤
      L*Probe.avg (factoryRawTapeLaw F t) (factoryRootBill F t L) +
        bad (factoryRawTapeLaw F t) (actualBandTape F t) := by
  dsimp only
  let _ : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let _ : NeZero (t^400*F.u) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let I := Fin (t^400*F.u)
  let c := fun i : I => (finProdFinEquiv.symm i : Fin (t^400)×Fin F.u)
  let l := book (n:=t^400) F.sampler.left
  let r := book (n:=t^400) F.sampler.right
  let target := fun x j => replacementRun (idealNominalTransition F.sampler v L (nominalClauseRoot x j d))
    (f x j) L (encodeEvents L [])
  rw [← original_uniformClauseWord F t target]
  have hT (z : FactoryRawTape F t) : 0≤factoryRootBill F t L z := by
    have hgap := fixed_root_gap t L ht
    have htN : 2*L < t^390 := (Nat.le_add_left (2*L) (t^300)).trans_lt hgap
    have htC : ((2*L : ℕ) : ℝ) < ((t^390 : ℕ) : ℝ) := Nat.cast_lt.mpr htN
    have ht' : (2*(L:ℝ))<(t:ℝ)^390 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using htC
    unfold factoryRootBill
    dsimp only
    have hn : 0≤(t:ℝ) := Nat.cast_nonneg t
    have hn300 : 0 ≤ (t : ℝ)^300 := pow_nonneg hn 300
    have hn390 : 0 ≤ (t : ℝ)^390 := pow_nonneg hn 390
    have hL : (0 : ℝ) ≤ (↑(2*L+(1+2*L)*max 3 (F.u*3) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact add_nonneg (add_nonneg (div_nonneg hn300 (sub_pos.mpr ht').le)
      (div_nonneg hL hn390))
      (add_nonneg (colorMarkBudget_nonneg_simple _ _ _) (colorMarkBudget_nonneg_simple _ _ _))
  let test := fun (z : FactoryRawTape F t) (P : PhysicalPool l r z) (i : I) =>
    let j := c i
    let q := macroClauseRoot v j.1 j.2 d
    let dummy : MacroSocket (t^400) F.u := Sum.inl (j.1,finProdFinEquiv (j.2,0))
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    f (z.1 j.1) j.2 (observeNominalReport v z.1 L q (physicalTrace L next L P))
  have hto (z : FactoryRawTape F t) (i : I) : 0≤target (z.1 (c i).1) (c i).2 :=
    (replacementRun_range _ _ (h0 _ _) (h1 _ _) _ _).1
  have hti (z : FactoryRawTape F t) (i : I) : target (z.1 (c i).1) (c i).2≤1 :=
    (replacementRun_range _ _ (h0 _ _) (h1 _ _) _ _).2
  have h := avg_stacked_compare_bad (factoryRawTapeLaw F t)
    (fun z : FactoryRawTape F t => Probe.uniform (PhysicalPool l r z)) (Probe.uniform I)
    (actualBandTape F t) (fun z => L*factoryRootBill F t L z)
    (fun z => mul_nonneg (by positivity) (hT z))
    test (fun z i => target (z.1 (c i).1) (c i).2) (fun _ _ _ => h0 _ _ _) (fun _ _ _ => h1 _ _ _)
    hto hti (fun z i hg => by
      let j := c i
      let dummy : MacroSocket (t^400) F.u := Sum.inl (j.1,finProdFinEquiv (j.2,0))
      have h := factoryGoodTape_nominal_compare F t W z hg v L d ht j.1 j.2 dummy (f (z.1 j.1) j.2)
        (h0 _ _) (h1 _ _)
      dsimp only at h
      rw [markQueue_macroClauseRoot] at h
      exact h)
  rw [Probe.scale] at h
  have he : Probe.avg (factoryPhysicalLaw F t) (fun w =>
      Probe.avg (Probe.uniform I) (fun i => target (w.1.1 (c i).1) (c i).2)) =
      Probe.avg (factoryRawTapeLaw F t) (fun z =>
        Probe.avg (Probe.uniform I) (fun i => target (z.1 (c i).1) (c i).2)) := by
    unfold factoryPhysicalLaw physicalBaseLaw factoryRawTapeLaw
    rw [avg_stacked]
    simp only [Probe.avg_const]
  rw [he]
  exact h

#print axioms factoryRoot_nominal_average
end Response.SATModel.EnergyBridge

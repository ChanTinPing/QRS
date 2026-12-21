module

public import SATEnergyCappedRootProbe
public import SATEnergyRandomizedRootRepair
@[expose] public section

/-! Bound ordinary finite factory repairs by one ideal finite-word capped
repair read, after fixed radius and finite factory tables are frozen. This
does not replace the ideal finite-word read by the untruncated tree. -/
-- The physical factory uses fixed powers up to 400.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical Topology
open Filter Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue RepairClockInput

theorem avg_independent_swap {U V : Type} [Fintype U] [Fintype V]
    (p : Probe.Law U) (q : Probe.Law V) (f : U → V → ℝ) :
    Probe.avg p (fun u => Probe.avg q (f u)) =
      Probe.avg q (fun v => Probe.avg p (fun u => f u v)) := by
  unfold Probe.avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  ring

theorem privateBankAvg_swap {U V : Type} [Fintype U] [Fintype V]
    (δ : UnitInterval) (L : ℕ) (p : Probe.Law U) (f : FiniteClockBank V L → U → ℝ) :
    privateBankAvg δ L (fun z => Probe.avg p (f z)) =
      Probe.avg p (fun u => privateBankAvg δ L (fun z => f z u)) :=
  avg_independent_swap _ _ _

theorem avg_stacked_fst_only {U : Type} [Fintype U] (p : Probe.Law U)
    {V : U → Type} [∀ u,Fintype (V u)] (K : ∀ u,Probe.Law (V u)) (f : U → ℝ) :
    Probe.avg (stacked p K) (fun z => f z.1)=Probe.avg p f := by
  rw [avg_stacked]
  exact congrArg (Probe.avg p) (funext (fun u => Probe.avg_const (K u) (f u)))

theorem privateBankAvg_nonneg {V : Type} [Fintype V]
    (δ : UnitInterval) (L : ℕ) (f : FiniteClockBank V L → ℝ) (h : ∀ x,0≤f x) :
    0≤privateBankAvg δ L f := by unfold privateBankAvg; exact Probe.nonneg _ h

theorem actual_repairs_le_generic_bank {α : ℝ} (F : PaperFactory α) (t : ℕ)
    [NeZero (PhysicalM F t)] {I : Type} [Fintype I]
    (source : Fin (PhysicalN F t) → I) (δ : UnitInterval) (caps : List ℕ)
    (hard : FactoryPhysical F t → Fin (PhysicalN F t) → Option Bool) :
    F.repairs t≤F.ratio t*Probe.avg (factoryPhysicalLaw F t) (fun w =>
      privateBankAvg δ caps.length (fun z : FiniteClockBank I caps.length =>
        Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t hard
          (fun _ v => rowOfPrivateBank z (source v)) (fun _ v => z.2 (source v)) caps w))) := by
  exact actual_repairs_le_randomized_root_failure F t (fun _ => finiteClockBankLaw δ I caps.length)
    (fun _ => hard) (fun z _ v => rowOfPrivateBank z (source v)) (fun z _ v => z.2 (source v)) caps

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (hardWord : X → Fin p → Option Bool) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)

def cappedFactoryMean (t : ℕ) : ℝ :=
  let F := repeatedWordFactory hα G v hfit
  if ht : 0<t then
    let _ : NeZero (PhysicalM F t) := ⟨Nat.mul_ne_zero (pow_ne_zero _ ht.ne') (NeZero.ne _)⟩
    Probe.avg (factoryPhysicalLaw F t) (fun w =>
      privateBankAvg (V:=Fin (population α u t)) δ caps.length (fun z =>
        Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t
          (fun w => wordTrialHard hα G v hfit t w hardWord)
          (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w)))
  else 0

set_option maxHeartbeats 3000000 in
theorem cappedFactoryMean_le_probe (t : ℕ) (ht : 0<t)
    (W : Garden.Window.Natural (repeatedWordFactory hα G v hfit).sampler t)
    (hL : 3*(max 3 (u*3)+1)^(2*caps.sum+3)≤L) :
    let F := repeatedWordFactory hα G v hfit
    cappedFactoryMean hα G v hfit hardWord δ caps t ≤
      factoryActualRootProbe F v L (2*caps.sum+2) (codedPacketRepairProbe v hardWord δ caps L) t +
        bad (factoryRawTapeLaw F t) (actualBandTape F t) := by
  let F := repeatedWordFactory hα G v hfit
  let _ : NeZero (t^400) := ⟨pow_ne_zero _ ht.ne'⟩
  let _ : NeZero (PhysicalM F t) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let _ : NeZero (t^400*u) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let f := codedPacketRepairProbe v hardWord δ caps L
  let raw := factoryRawTapeLaw F t
  let Q := Probe.uniform (Fin (t^400*u))
  let realFail := fun (w : repeatedPhysical hα G v hfit t)
      (z : FiniteClockBank (Fin (population α u t)) caps.length) (c : Fin (t^400*u)) =>
    factoryRootFailure F t (fun _ => wordTrialHard hα G v hfit t w hardWord)
      (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w c
  let nominalFail := fun (w : repeatedPhysical hα G v hfit t) (c : Fin (t^400*u)) =>
    let ij := (finProdFinEquiv.symm c : Fin (t^400)×Fin u)
    let q := macroClauseRoot v ij.1 ij.2 (2*caps.sum+2)
    let dummy : MacroSocket (t^400) u := Sum.inl (ij.1,finProdFinEquiv (ij.2,0))
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    f (w.1.1 ij.1) ij.2 (observeNominalReport v w.1.1 L q (physicalTrace L next L w.2))
  let T := factoryPhysicalLaw F t
  let toll := fun (w : repeatedPhysical hα G v hfit t) => if actualBandTape F t w.1 then (0:ℝ) else 1
  have hPoint (w : repeatedPhysical hα G v hfit t) (c : Fin (t^400*u)) :
      privateBankAvg δ caps.length (fun z => realFail w z c) ≤ nominalFail w c+toll w := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
    have hh : queuePotential (max 3 (u*3)) (macroClauseRoot v i j (2*caps.sum+2))≤L := by
      rw [macroClauseRoot_fuel]
      exact hL
    have h := actualCappedRoot_le_packet_probe hα G v hfit t w hardWord δ caps i j L hh
    dsimp only at h
    have hN : nominalFail w (finProdFinEquiv (i,j)) =
        f (w.1.1 i) j (observeNominalReport v w.1.1 L (macroClauseRoot v i j (2*caps.sum+2))
          (physicalTrace L (scheduledSource (macroOwnerOf v) (macroOwnerSockets v)
            (macroClauseRoot v i j (2*caps.sum+2)) (Sum.inl (i,finProdFinEquiv (j,0)))) L w.2)) := by
      unfold nominalFail
      rw [Equiv.symm_apply_apply]
    rw [hN]
    refine h.trans (add_le_add_right ?_ _)
    by_cases hw : actualBandTape F t w.1
    · have hfit := actualBand_fit F t W w.1 hw
      change (if typedFit F t w then 0 else 1) ≤ (if actualBandTape F t w.1 then 0 else 1)
      rw [ite_eq_left hfit,ite_eq_left hw]
    · unfold toll
      rw [ite_eq_right hw]
      split_ifs <;> norm_num
  have hT : Probe.avg T toll=bad raw (actualBandTape F t) := by
    rw [bad_avg]
    unfold T toll factoryPhysicalLaw physicalBaseLaw raw factoryRawTapeLaw
    exact avg_stacked_fst_only (V:=fun w : FactoryRawTape F t =>
      PhysicalPool (book (n:=t^400) F.sampler.left) (book (n:=t^400) F.sampler.right) w)
      raw (fun _ => Probe.uniform _) (fun w : FactoryRawTape F t =>
        if actualBandTape F t w then (0:ℝ) else 1)
  have hMain := Probe.mono T (fun w => Probe.mono Q (hPoint w))
  simp_rw [Probe.add,Probe.avg_const] at hMain
  rw [hT] at hMain
  change cappedFactoryMean hα G v hfit hardWord δ caps t ≤
    factoryActualRootProbe F v L (2*caps.sum+2) f t + bad raw (actualBandTape F t)
  have hC : cappedFactoryMean hα G v hfit hardWord δ caps t =
      Probe.avg T (fun w => privateBankAvg δ caps.length (fun z => Probe.avg Q (realFail w z))) := by
    unfold cappedFactoryMean
    rw [dite_eq_left ht]
    rfl
  have hP : factoryActualRootProbe F v L (2*caps.sum+2) f t =
      Probe.avg T (fun w => Probe.avg Q (nominalFail w)) := by
    unfold factoryActualRootProbe
    rw [dite_eq_left ht]
    rfl
  rw [hC,hP]
  simp_rw [privateBankAvg_swap]
  exact hMain

set_option maxHeartbeats 2300000 in
theorem factory_repairs_eventual_le_ideal (ε : ℝ) (hε : 0<ε)
    (hL : 3*(max 3 (u*3)+1)^(2*caps.sum+3)≤L) :
    let F := repeatedWordFactory hα G v hfit
    let b := factoryIdealRootProbe F v L (2*caps.sum+2) (codedPacketRepairProbe v hardWord δ caps L)
    ∀ᶠ t : ℕ in atTop,F.repairs t ≤ (α+1)*(b+ε) := by
  let F := repeatedWordFactory hα G v hfit
  let f := codedPacketRepairProbe v hardWord δ caps L
  let Y := factoryActualRootProbe F v L (2*caps.sum+2) f
  let b := factoryIdealRootProbe F v L (2*caps.sum+2) f
  have hY : Tendsto Y atTop (𝓝 b) := factoryActualRootProbe_tendsto F v L (2*caps.sum+2) f
    (fun x j a => (packetRepairProbe_range v hardWord δ caps L x j _).1)
    (fun x j a => (packetRepairProbe_range v hardWord δ caps L x j _).2)
  have hB := hY.add (factory_actual_band_vanishes F)
  simp only [add_zero] at hB
  have hεt : ∀ᶠ t in atTop,Y t+bad (factoryRawTapeLaw F t) (actualBandTape F t)<b+ε :=
    hB.eventually_lt_const (lt_add_of_pos_right _ hε)
  have hRatio := (F.density hα).eventually_lt_const (show α<α+1 by linarith)
  filter_upwards [hεt,hRatio,Garden.Window.ample F.sampler,eventually_ge_atTop (1:ℕ)] with t he hr hW ht
  have ht' : 0<t := by omega
  let _ : NeZero (t^400) := ⟨pow_ne_zero _ ht'.ne'⟩
  let _ : NeZero (PhysicalM F t) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h₀ : F.repairs t ≤ F.ratio t*cappedFactoryMean hα G v hfit hardWord δ caps t := by
    unfold cappedFactoryMean
    rw [dite_eq_left ht']
    exact actual_repairs_le_generic_bank F t (id : Fin (population α u t) → _) δ caps
      (fun w => wordTrialHard hα G v hfit t w hardWord)
  have hCut := cappedFactoryMean_le_probe hα G v hfit hardWord δ caps L t ht' hW hL
  have hRat : 0≤F.ratio t := by unfold PaperFactory.ratio; positivity
  have hMean : 0≤cappedFactoryMean hα G v hfit hardWord δ caps t := by
    unfold cappedFactoryMean
    rw [dite_eq_left ht']
    refine Probe.nonneg _ (fun w => privateBankAvg_nonneg δ caps.length _ (fun z =>
      Probe.nonneg _ (fun i => ?_)))
    unfold factoryRootFailure
    dsimp only
    split_ifs <;> norm_num
  exact h₀.trans ((mul_le_mul_of_nonneg_right hr.le hMean).trans
    (mul_le_mul_of_nonneg_left (hCut.trans he.le) (by linarith)))

#print axioms cappedFactoryMean_le_probe
#print axioms factory_repairs_eventual_le_ideal
end Response.SATModel.EnergyBridge
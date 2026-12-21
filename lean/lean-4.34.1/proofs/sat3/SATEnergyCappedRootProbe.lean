module

public import SATEnergyFactoryCappedPacketAverage
public import SATEnergyFactoryRootLimit
@[expose] public section

/-! The bounded tagged packet read used by the ordinary factory limit.
An aborted exploration costs one; an inactive clause costs nothing.
Both decisions depend only on the marked transcript. -/
noncomputable section
open scoped Classical Topology
open Filter Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue RepairClockInput

def packetRepairProbe {X : Type} {u p : ℕ} (v : Inventory p u)
    (hardWord : X → Fin p → Option Bool) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
    (x : X) (j : Fin u) (report : List (NominalEvent X u)) : ℝ :=
  if NominalEvent.abort∈report then 1 else
    let E := rootNamedPacket v x j (2*caps.sum+2) report
    let P := namedLiteralPacket v E
    let h := packetHard v hardWord E
    privateBankAvg (V:=Fin (L+1)) δ caps.length (fun z =>
      let N := packetClock P h (rowOfAddress id z) (fallbackOfAddress id z)
      if N.active 0 ∧ N.clauseFailure caps 0 then (1:ℝ) else 0)

def codedPacketRepairProbe {X : Type} {u p : ℕ} (v : Inventory p u)
    (hardWord : X → Fin p → Option Bool) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
    (x : X) (j : Fin u) (report : EncodedEvents (NominalEvent X u) L) : ℝ :=
  packetRepairProbe v hardWord δ caps L x j (decodeEvents L report)

theorem RepairClockInput.privateBankAvg_range {V : Type} [Fintype V] (δ : UnitInterval) (L : ℕ)
    (f : FiniteClockBank V L → ℝ) (h : ∀ x,f x∈Set.Icc (0:ℝ) 1) :
    privateBankAvg δ L f ∈ Set.Icc (0:ℝ) 1 := by
  unfold privateBankAvg
  refine ⟨Probe.nonneg _ (fun x => (h x).1),?_⟩
  calc
    _ ≤ Probe.avg (finiteClockBankLaw δ V L) (fun _ => (1:ℝ)) := Probe.mono _ (fun x => (h x).2)
    _ = 1 := Probe.avg_const _ _

theorem packetRepairProbe_range {X : Type} {u p : ℕ} (v : Inventory p u)
    (hardWord : X → Fin p → Option Bool) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
    (x : X) (j : Fin u) (report : List (NominalEvent X u)) :
    packetRepairProbe v hardWord δ caps L x j report∈Set.Icc (0:ℝ) 1 := by
  unfold packetRepairProbe
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · apply privateBankAvg_range
    intro z
    dsimp only
    split_ifs <;> norm_num

theorem decode_observed_nominal {X : Type} {n u p L : ℕ}
    (v : Inventory p u) (tape : Fin n → X) (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (tr : List (MacroSocket n u×MacroSocket n u)) (h : tr.length≤L) :
    decodeEvents L (observeNominalReport v tape L q (encodeTrace L tr)) =
      physicalNominalReport v tape q tr := by
  rw [observeNominalReport,unencode_encodeTrace L tr h,decodeEvents_encode]
  · rfl
  · simpa only [physicalMarkReport_length,List.length_nil,zero_add] using h

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

set_option maxHeartbeats 2300000 in
theorem actualCappedRoot_le_packet_probe
    (w : repeatedPhysical hα G v hfit t) (hardWord : X → Fin p → Option Bool)
    (δ : UnitInterval) (caps : List ℕ) (i : Fin (t^400)) (j : Fin u) (L : ℕ)
    (hL : queuePotential (max 3 (u*3)) (macroClauseRoot v i j (2*caps.sum+2))≤L) :
    let F := repeatedWordFactory hα G v hfit
    let q := macroClauseRoot v i j (2*caps.sum+2)
    let dummy : MacroSocket (t^400) u := Sum.inl (i,finProdFinEquiv (j,0))
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let hard := wordTrialHard hα G v hfit t w hardWord
    privateBankAvg (V:=Fin (population α u t)) δ caps.length (fun z =>
      factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w
        (finProdFinEquiv (i,j))) ≤
    codedPacketRepairProbe v hardWord δ caps L (w.1.1 i) j
      (observeNominalReport v w.1.1 L q (physicalTrace L next L w.2)) +
      if typedFit F t w then 0 else 1 := by
  let F := repeatedWordFactory hα G v hfit
  let tape : Fin (t^400) → X := w.1.1
  let q := macroClauseRoot v i j (2*caps.sum+2)
  let dummy : MacroSocket (t^400) u := Sum.inl (i,finProdFinEquiv (j,0))
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let tr : List (MacroSocket (t^400) u × MacroSocket (t^400) u) := mateTrace w.2.val next L
  let report := physicalNominalReport v tape q tr
  let hard := wordTrialHard hα G v hfit t w hardWord
  let realTest := fun z : FiniteClockBank (Fin (population α u t)) caps.length =>
    factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w
      (finProdFinEquiv (i,j))
  have htest : privateBankAvg δ caps.length realTest≤1 := (privateBankAvg_range δ caps.length realTest (by
    intro z
    unfold realTest factoryRootFailure
    dsimp only
    split_ifs <;> norm_num)).2
  have hl : tr.length≤L := le_of_eq (mateTrace_length w.2.val next L)
  have hd : decodeEvents L (observeNominalReport v tape L q (physicalTrace L next L w.2))=report :=
    decode_observed_nominal v tape q tr hl
  change privateBankAvg δ caps.length realTest ≤
    packetRepairProbe v hardWord δ caps L (tape i) j
      (decodeEvents L (observeNominalReport v tape L q (physicalTrace L next L w.2))) +
      if typedFit F t w then 0 else 1
  rw [hd]
  by_cases hA : typedFit F t w
  · rw [ite_eq_left hA,add_zero]
    unfold packetRepairProbe
    by_cases ha : NominalEvent.abort∈report
    · rwa [ite_eq_left ha]
    · rw [ite_eq_right ha]
      exact le_of_eq (actualCappedRoot_packet_averages hα G v hfit t w hA hardWord δ caps i j dummy L hL ha)
  · rw [ite_eq_right hA]
    exact htest.trans (le_add_of_nonneg_left
      (packetRepairProbe_range v hardWord δ caps L (tape i) j report).1)

#print axioms packetRepairProbe_range
#print axioms actualCappedRoot_le_packet_probe
end Response.SATModel.EnergyBridge
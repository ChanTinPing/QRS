module

public import SATEnergyQueryBudgetOnBand
public import SATEnergyNominalTelescope
public import SATEnergyOriginalUniformClause
@[expose] public section

/-! Consequence for one fixed original root on any good physical macro tape.
The finite probe is now allowed to be an arbitrary bounded function of the
whole marked socket-window transcript, not just a one-edge event. -/
-- The physical factory uses fixed powers up to 400.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (t^400)]

def factoryRootBill (L : ℕ) (z : FactoryRawTape F t) : ℝ :=
  let q := rawMacroPositionLaw (b:=F.u*3) F.sampler.q
  let qEmp := empiricalMacroMarkLaw (t^400) (fun x (i : Fin (F.u*3)) => (x,i)) z.1
  (t:ℝ)^300/((t:ℝ)^390-2*L) + (2*L+(1+2*L)*max 3 (F.u*3):ℕ)/(t:ℝ)^390 +
  (colorMarkBudget (fun z : F.X×Fin (F.u*3) => F.sampler.right z.1 z.2) qEmp q +
    colorMarkBudget (fun z : F.X×Fin (F.u*3) => F.sampler.left z.1 z.2) qEmp q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
theorem factoryGoodTape_nominal_compare (W : Garden.Window.Natural F.sampler t)
    (z : FactoryRawTape F t) (good : actualBandTape F t z) {Ptype : ℕ}
    (v : Inventory Ptype F.u) (L d : ℕ) (ht : 2+2*L≤t) (i : Fin (t^400)) (j : Fin F.u)
    (dummy : MacroSocket (t^400) F.u)
    (f : EncodedEvents (NominalEvent F.X F.u) L → ℝ) (h0 : ∀ a,0≤f a) (h1 : ∀ a,f a≤1) :
    letI : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
    let l := book (n:=t^400) F.sampler.left
    let r := book (n:=t^400) F.sampler.right
    let q := macroClauseRoot v i j d
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    |Probe.avg (Probe.uniform (PhysicalPool l r z))
      (fun P => f (observeNominalReport v z.1 L q (physicalTrace L next L P))) -
      replacementRun (idealNominalTransition F.sampler v L (markQueue z.1 q.todo)) f L
        (encodeEvents L [])| ≤ L*factoryRootBill F t L z := by
  let zlen : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let _ := zlen
  let l := book (n:=t^400) F.sampler.left
  let r := book (n:=t^400) F.sampler.right
  let q := macroClauseRoot v i j d
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  have gap := fixed_root_gap t L ht
  have htN : 2*L < t^390 := (Nat.le_add_left (2*L) (t^300)).trans_lt gap
  have htC : ((2*L : ℕ) : ℝ) < ((t^390 : ℕ) : ℝ) := Nat.cast_lt.mpr htN
  have ht' : (2*(L:ℝ))<(t:ℝ)^390 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using htC
  have hD : 0≤factoryRootBill F t L z := by
    unfold factoryRootBill
    dsimp only
    have hn : 0≤(t:ℝ) := Nat.cast_nonneg t
    have hn300 : 0 ≤ (t : ℝ)^300 := pow_nonneg hn 300
    have hn390 : 0 ≤ (t : ℝ)^390 := pow_nonneg hn 390
    have hL : (0 : ℝ) ≤ (↑(2*L+(1+2*L)*max 3 (F.u*3) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine add_nonneg (add_nonneg (div_nonneg hn300 (sub_pos.mpr ht').le)
      (div_nonneg hL hn390)) ?_
    exact add_nonneg (colorMarkBudget_nonneg_simple _ _ _) (colorMarkBudget_nonneg_simple _ _ _)
  apply actualNominal_telescope F.sampler v z.1 L q (macroClauseRoot_valid v i j d) dummy
    (max 3 (F.u*3)) (macroOwner_degree v) _ hD _ f h0 h1
  intro P k hk
  dsimp only
  intro _live
  let x := traceSource P next k
  let old := tracePins P.val next k
  let o := (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)).owners.card
  have hs : P.val.stock (col (l z.1) (r z.1) x) ≤ t^300 :=
    actualGoodTape_both_stocks F t W ⟨z,P⟩ good _
  have ho : o≤1+2*L :=
    (actualMacroRoot_old_owner_bill v i j d k dummy P.val).trans (by omega)
  have hC : t^390≤Nat.card (AllColour (col (l z.1) (r z.1)) (col (l z.1) (r z.1) x)) := by
    rw [Nat.card_eq_fintype_card]
    exact actualBand_colour_floor F t W z good _
  have hG : t^390≤Nat.card (FullOpposite Bipartite.flip (col (l z.1) (r z.1)) x) := by
    rw [Nat.card_eq_fintype_card]
    exact actualBand_colour_floor F t W z good _
  have he := queryBudget_from_band P.val next k L (t^300) (t^390) (max 3 (F.u*3)) o hk.le gap ho hs hC hG
  dsimp only at he ⊢
  have hstock := congrFun P.property (col (l z.1) (r z.1) x)
  rw [hstock] at he
  refine ⟨he.1,?_⟩
  unfold nominalEventCharge factoryRootBill
  dsimp only
  simp only [Nat.cast_pow] at he
  exact add_le_add_left he.2 _

#print axioms factoryGoodTape_nominal_compare
end Response.SATModel.EnergyBridge

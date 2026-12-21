module

public import SATEnergyCleanRootPacket
public import SATEnergyCanonicalBankTransport
@[expose] public section

/-! Equality of the actual factory's capped root test and its single named
packet, conditional on a nonaborting physical read and a fitted macro tape.
The two independent label arrays are averaged only after the same geometric
variables have been selected. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue RepairClockInput

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

def RepairClockInput.packetStoredEmbedding {V C : Type} (W : RepairClockInput V C)
    (Q : Finset C) (extra : Finset V) : {x // x∈W.storedVars Q extra} ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem RepairClockInput.clauseBall_resetPrivate {V C : Type} (W : RepairClockInput V C)
    (row : V → ℕ → Option Bool×Bool) (fb : V → Bool) (v : V) (n : ℕ) :
    (W.resetPrivate row fb).clauseBall v n=W.clauseBall v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [clauseBall,ih]
    rfl

theorem RepairClockInput.storedClock_resetPrivate {V C : Type} (W : RepairClockInput V C)
    (Q : Finset C) (extra : Finset V) {L : ℕ} (bank : FiniteClockBank V L) :
    (W.resetPrivate (rowOfPrivateBank bank) bank.2).storedClock Q extra =
      let z := restrictFiniteClockBank (W.packetStoredEmbedding Q extra) L bank
      (W.storedClock Q extra).resetPrivate (rowOfPrivateBank z) z.2 := rfl

theorem RepairClockInput.completeSeen_mem {V C : Type} [Fintype C] (W : RepairClockInput V C)
    (seen : C → Fin 3 → Prop) (c : C) :
    c∈W.completeSeen seen ↔ W.active c ∧ ∀ j,seen c j := by
  unfold completeSeen
  exact (Finset.mem_filter).trans (and_iff_right (mem_univ _))

theorem RepairClockInput.privateBankAvg_const {V : Type} [Fintype V] (δ : UnitInterval) (L : ℕ) (r : ℝ) :
    privateBankAvg (V:=V) δ L (fun _ => r)=r := by unfold privateBankAvg; exact Probe.avg_const _ _

set_option maxHeartbeats 3500000 in
theorem actualCappedRoot_packet_averages
    (w : repeatedPhysical hα G v hfit t) (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (hardWord : X → Fin p → Option Bool) (δ : UnitInterval) (caps : List ℕ)
    (i : Fin (t^400)) (j : Fin u) (dummy : MacroSocket (t^400) u) (L : ℕ)
    (hL : queuePotential (max 3 (u*3)) (macroClauseRoot v i j (2*caps.sum+2))≤L)
    (ok : let q := macroClauseRoot v i j (2*caps.sum+2)
      let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      NominalEvent.abort ∉ physicalNominalReport v w.1.1 q (mateTrace w.2.val next L)) :
    let F := repeatedWordFactory hα G v hfit
    let q := macroClauseRoot v i j (2*caps.sum+2)
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let report := physicalNominalReport v w.1.1 q (mateTrace w.2.val next L)
    let E := rootNamedPacket v (w.1.1 i) j (2*caps.sum+2) report
    let P := namedLiteralPacket v E
    let hN := packetHard v hardWord E
    let c := finProdFinEquiv (i,j)
    let hard := wordTrialHard hα G v hfit t w hardWord
    privateBankAvg (V:=Fin (population α u t)) δ caps.length (fun z =>
      factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w c) =
    privateBankAvg (V:=Fin (L+1)) δ caps.length (fun z =>
      let N := packetClock P hN (rowOfAddress id z) (fallbackOfAddress id z)
      if N.active 0 ∧ N.clauseFailure caps 0 then (1:ℝ) else 0) := by
  let F := repeatedWordFactory hα G v hfit
  let tape : Fin (t^400) → X := w.1.1
  let q := macroClauseRoot v i j (2*caps.sum+2)
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let M : MacroSocket (t^400) u → MacroSocket (t^400) u := w.2.val.mate
  let tr := mateTrace w.2.val next L
  let edges := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q tr
  let report : List (NominalEvent X u) := physicalNominalReport v tape q tr
  let a : MacroOwner (t^400) u p := (i,Sum.inl j)
  let names := [a]++edges.map (macroOwnerOf v ∘ Prod.snd)
  let E : List (NamedMarkEdge X u) := rootNamedPacket v (tape i) j (2*caps.sum+2) report
  let P := namedLiteralPacket v E
  let hN := packetHard v hardWord E
  let c := finProdFinEquiv (i,j)
  let hard := wordTrialHard hα G v hfit t w hardWord
  let W : RepairClockInput (Fin (population α u t)) (Fin (t^400*u)) := factoryWithClock F t w hard (fun _ _ => (none,false)) (fun _ => false)
  let N := packetClock P hN (fun _ _ => (none,false)) (fun _ => false)
  let seen := actualPacketSeen hα G v hfit t w edges
  let Q := W.completeSeen seen
  obtain ⟨hE,hEdges,hNames,h0,hlen⟩ := cleanRootPacket_exact v w.1.1 i j (2*caps.sum+2) L dummy w.2.val ok
  have hE' : E=edges.map (namedPhysicalEdge v tape names) := hE
  have hm (b : Fin (t^400)×Fin (u*3))
      (hb : ∃ e∈edges,e.1=Sum.inr b ∨ e.2=Sum.inr b) :
      hN (visitNumber names (macroOwnerOf v (Sum.inr b))) =
        hard (macroNames (repeat_fits_population hα p u t hfit) (b.1,(v (finProdFinEquiv.symm b.2)).1)) := by
    unfold hN
    rw [hE',packetHard_physical v hardWord tape edges names hNames b hb]
    exact (wordTrialHard_names hα G v hfit t w hardWord (b.1,(v (finProdFinEquiv.symm b.2)).1)).symm
  have he : ∃ I : View (W.storedClock Q ∅) N,
      (∀ z,I.clauses z=visitNumber names (factoryClauseOwner t z.val)) ∧ (∀ x,I.vars x<names.length) := by
    unfold N P hN
    rw [hE']
    apply actualPacket_clockView hα G v hfit t w hw edges names a hEdges hNames
    intro b hb
    exact ⟨by rw [← hE']; exact hm b hb,fun _ => rfl,rfl⟩
  obtain ⟨I,hI,hB⟩ := he
  have hi : factoryClauseOwner (u:=u) (p:=p) t c=a := by
    unfold c a factoryClauseOwner
    rw [Equiv.symm_apply_apply]
  have good := noAbort_of_report v w.1.1 q (macroClauseRoot_valid v i j _) dummy w.2.val L ok
  have hQ (ha : W.active c) (k : Fin 3) :
      W.clauseBall (W.port c k).1 caps.sum ⊆ (Q : Set (Fin (t^400*u))) := by
    intro e he
    have heAct := memClauseBall_active W he
    change e∈W.completeSeen seen
    refine (W.completeSeen_mem seen e).mpr ⟨heAct,?_⟩
    exact factoryClock_ball_in_live_read hα G v hfit t w hw hard
      (fun _ _ => (none,false)) (fun _ => false) caps i j dummy L hL good ha k e he
  have hOrigin (r : {c // c∈Q}) : factoryClauseOwner t r.val∈names := by
    have hs := ((W.completeSeen_mem seen r.val).mp r.property).2 (0:Fin 3)
    change (factoryClauseSocket t r.val 0,M (factoryClauseSocket t r.val 0))∈edges ∨
      (M (factoryClauseSocket t r.val 0),factoryClauseSocket t r.val 0)∈edges at hs
    rcases hs with hs|hs
    · exact (factoryClauseSocket_owner v t r.val 0) ▸ (hNames _ hs).1
    · exact (factoryClauseSocket_owner v t r.val 0) ▸ (hNames _ hs).2
  have hActive : N.active 0 ↔ W.active c := by
    constructor
    · intro hb
      obtain ⟨r,hr⟩ := I.covers 0 hb
      have hh := (hI r).symm.trans (hr.trans h0.symm)
      have he := visitNumber_inj_on names (hOrigin r) (List.mem_append_left _ (List.mem_singleton_self a)) hh
      have hh : factoryClauseOwner (u:=u) (p:=p) t r.val=factoryClauseOwner t c := he.trans hi.symm
      have ee : r.val=c := by
        apply finProdFinEquiv.symm.injective
        exact Prod.ext (congrArg (fun z : MacroOwner (t^400) u p => z.1) hh)
          (Sum.inl.inj (congrArg (fun z : MacroOwner (t^400) u p => z.2) hh))
      exact ee ▸ ((W.completeSeen_mem seen r.val).mp r.property).1
    · intro ha
      have hm : c∈W.clauseBall (W.port c 0).1 caps.sum :=
        (W.ball_mono _ (Nat.zero_le _)) ⟨ha,0,rfl⟩
      let r : {c // c∈Q} := ⟨c,hQ ha 0 hm⟩
      have he : I.clauses r=0 := (hI r).trans ((congrArg (visitNumber names) hi).trans h0)
      exact he ▸ (I.active r).mpr ha
  by_cases ha : W.active c
  · have hm : c∈W.clauseBall (W.port c 0).1 caps.sum :=
      (W.ball_mono _ (Nat.zero_le _)) ⟨ha,0,rfl⟩
    let r : {c // c∈Q} := ⟨c,hQ ha 0 hm⟩
    have hIdx : I.clauses r=0 := (hI r).trans ((congrArg (visitNumber names) hi).trans h0)
    have h := avg_private_clause_same_view I (N:=L+1) (L:=caps.length)
      (fun x => (hB x).trans_le hlen) (W.packetStoredEmbedding Q ∅) δ caps r
    have hLeft : privateBankAvg (V:=Fin (population α u t)) δ caps.length (fun z =>
        factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w c) =
      privateBankAvg (V:=Fin (population α u t)) δ caps.length (fun z =>
        let y := restrictFiniteClockBank (W.packetStoredEmbedding Q ∅) caps.length z
        if ((W.storedClock Q ∅).resetPrivate (rowOfPrivateBank y) y.2).clauseFailure caps r then
          (1:ℝ) else 0) := by
      apply congrArg (privateBankAvg (V:=Fin (population α u t)) δ caps.length)
      funext z
      let R := W.resetPrivate (rowOfPrivateBank z) z.2
      have hr (k : Fin 3) : R.clauseBall (R.port c k).1 caps.sum⊆(Q : Set (Fin (t^400*u))) := by
        change (W.resetPrivate (rowOfPrivateBank z) z.2).clauseBall (W.port c k).1 caps.sum⊆_
        rw [clauseBall_resetPrivate]
        exact hQ ha k
      have ht := R.clauseFailure_from_stored_window Q ∅ caps c r.property hr
      have he : R.storedClock Q ∅ =
          let y := restrictFiniteClockBank (W.packetStoredEmbedding Q ∅) caps.length z
          (W.storedClock Q ∅).resetPrivate (rowOfPrivateBank y) y.2 :=
        W.storedClock_resetPrivate Q ∅ z
      rw [he] at ht
      unfold factoryRootFailure
      exact ite_congr (propext ((and_iff_right ha).trans (Iff.of_eq ht)))
        (fun _ => rfl) (fun _ => rfl)
    have hRight : privateBankAvg (V:=Fin (L+1)) δ caps.length (fun z =>
        if (N.resetPrivate (rowOfAddress id z) (fallbackOfAddress id z)).clauseFailure caps (I.clauses r)
        then (1:ℝ) else 0) =
      privateBankAvg (V:=Fin (L+1)) δ caps.length (fun z =>
        let R := packetClock P hN (rowOfAddress id z) (fallbackOfAddress id z)
        if R.active 0 ∧ R.clauseFailure caps 0 then (1:ℝ) else 0) := by
      apply congrArg (privateBankAvg (V:=Fin (L+1)) δ caps.length)
      funext z
      change (if (N.resetPrivate _ _).clauseFailure caps (I.clauses r) then (1:ℝ) else 0) =
        (if N.active 0 ∧ (N.resetPrivate (rowOfAddress id z) (fallbackOfAddress id z)).clauseFailure caps 0 then
          (1:ℝ) else 0)
      rw [hIdx]
      exact ite_congr (propext (and_iff_right (hActive.mpr ha)).symm)
        (fun _ => rfl) (fun _ => rfl)
    exact hLeft.trans (h.trans hRight)
  · have hb : ¬N.active 0 := fun h => ha (hActive.mp h)
    dsimp only
    have hL' : (fun z : FiniteClockBank (Fin (population α u t)) caps.length =>
        factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w c) =
        fun _ => (0:ℝ) := by
      funext z
      unfold factoryRootFailure
      change (if W.active c ∧ _ then (1:ℝ) else 0)=_
      simp only [ha,false_and,ite_false]
    have hR' : (fun z : FiniteClockBank (Fin (L+1)) caps.length =>
        let R := packetClock P hN (rowOfAddress id z) (fallbackOfAddress id z)
        if R.active 0 ∧ R.clauseFailure caps 0 then (1:ℝ) else 0) = fun _ => 0 := by
      funext z
      change (if N.active 0 ∧ _ then (1:ℝ) else 0)=_
      simp only [hb,false_and,ite_false]
    change privateBankAvg δ caps.length (fun z : FiniteClockBank (Fin (population α u t)) caps.length =>
        factoryRootFailure F t (fun _ => hard) (fun _ => rowOfPrivateBank z) (fun _ => z.2) caps w c) =
      privateBankAvg δ caps.length (fun z : FiniteClockBank (Fin (L+1)) caps.length =>
        let R := packetClock P hN (rowOfAddress id z) (fallbackOfAddress id z)
        if R.active 0 ∧ R.clauseFailure caps 0 then (1:ℝ) else 0)
    rw [hL',hR']
    rw [privateBankAvg_const,privateBankAvg_const]

#print axioms actualCappedRoot_packet_averages
end Response.SATModel.EnergyBridge
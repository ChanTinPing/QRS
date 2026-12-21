module

public import SATEnergyNominalActualEvent
public import SATEnergyNominalMateSide
public import SATEnergyActualVarToClauseMark
@[expose] public section

/-! The finite nominal root query with actual conditional marks, both directions.
Only a live physical queue pays. Idle padding is exact and stays silent. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

def nominalEventCodeEquiv {X : Type} {u : ℕ} : NominalEvent X u ≃ Unit ⊕ Option (SideMark X u) where
  toFun a := match a with | .idle => .inl () | .abort => .inr none | .got z => .inr (some z)
  invFun a := match a with | .inl _ => .idle | .inr none => .abort | .inr (some z) => .got z
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨⟩|(_|_) <;> rfl

instance {X : Type} [Fintype X] {u : ℕ} : Fintype (NominalEvent X u) :=
  Fintype.ofEquiv (Unit ⊕ Option (SideMark X u)) nominalEventCodeEquiv.symm

variable {A X D : Type} [Fintype A] [Fintype X] {n u p : ℕ} [NeZero n] [NeZero (u*3)]
variable (G : Garden A X D (u*3)) (v : Inventory p u) (tape : Fin n → X)
variable {stock : Bool×A → ℕ}

def nominalRootRead (head : Option (SideMark X u)) : Probe.Law (NominalEvent X u) :=
  match head with
  | none => Response.SATGraph.push G.q (fun _ => .idle)
  | some (false,x,j) =>
    Response.SATGraph.push
      (colorConditional (fun z : X×Fin (u*3) => G.right z.1 z.2) (rawMacroPositionLaw (b:=u*3) G.q) (G.left x j))
      (fun z => .got (true,z))
  | some (true,x,j) =>
    Response.SATGraph.push
      (colorConditional (fun z : X×Fin (u*3) => G.left z.1 z.2) (rawMacroPositionLaw (b:=u*3) G.q) (G.right x j))
      (fun z => .got (false,z))

def nominalEventCharge (P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock)
    (next : List (MacroSocket n u×MacroSocket n u) → MacroSocket n u)
    (k : ℕ) (x : MacroSocket n u) (seen D : ℕ) : ℝ :=
  let l := book G.left tape
  let r := book G.right tape
  let old := tracePins P.val next k
  (stock (col l r x):ℝ)/Nat.card (UnseenColour (col l r) old (col l r x)) +
    ((blockedOpposite Bipartite.flip (col l r) x old).card:ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x) +
    ((seen*D:ℕ):ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x) +
    (colorMarkBudget (fun z : X×Fin (u*3) => G.right z.1 z.2)
      (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q) +
    colorMarkBudget (fun z : X×Fin (u*3) => G.left z.1 z.2)
      (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q))

def oldOwnerScore {V : Type} (seen : Finset V) (node : V) (old fresh : ℝ) : ℝ :=
  if node∈seen then old else fresh

theorem colorMarkBudget_nonneg_simple {Z C : Type} [Fintype Z] [Fintype C]
    (c : Z → C) (q r : Probe.Law Z) : 0≤colorMarkBudget c q r := by
  unfold colorMarkBudget
  exact sum_nonneg (fun a _ => by split_ifs; exacts [markedRowTV_nn c q r a,le_rfl])

set_option maxHeartbeats 2400000 in
theorem nominalPhysicalActual_step
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p)) (hq : Valid (macroOwnerOf v) ∅ q)
    (dummy : MacroSocket n u)
    (P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock) (k : ℕ)
    (D : ℕ) (hdeg : ∀ o : MacroOwner n u p,(univ.filter fun s => macroOwnerOf v s=o).card≤D)
    (hstock : let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
      let x := traceSource P next k
      z.todo≠[] → stock (col (book G.left tape) (book G.right tape) x) <
       Nat.card (UnseenColour (col (book G.left tape) (book G.right tape))
         (tracePins P.val next k) (col (book G.left tape) (book G.right tape) x)))
    (f : NominalEvent X u → ℝ) (h0 : ∀ z,0≤f z) (h1 : ∀ z,f z≤1) :
    letI : Nonempty (Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock) := ⟨P⟩
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
    let x := traceSource P next k
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool Bipartite.flip
        (col (book G.left tape) (book G.right tape)) stock))
        (keep (fun Q => mateTrace Q.val next k=mateTrace P.val next k)))
        (fun Q => actualNominalEvent v tape z (x,Q.val.mate x) |> f) -
      Probe.avg (nominalRootRead G ((markQueue tape z.todo).head?.map Prod.fst)) f| ≤
        if z.todo=[] then 0 else nominalEventCharge G tape P next k x z.owners.card D := by
  let l := book G.left tape
  let r := book G.right tape
  let _ : Nonempty (Pairing.Pool Bipartite.flip (col l r) stock) := ⟨P⟩
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
  let x := traceSource P next k
  let H := fun Q : Pairing.Pool Bipartite.flip (col l r) stock =>
    mateTrace Q.val next k=mateTrace P.val next k
  let a := Probe.uniform (Pairing.Pool Bipartite.flip (col l r) stock)
  let c := Pins.after a (keep H)
  change |Probe.avg c (fun Q => f (actualNominalEvent v tape z (x,Q.val.mate x))) -
    Probe.avg (nominalRootRead G ((markQueue tape z.todo).head?.map Prod.fst)) f| ≤ _
  have c_congr (f g : Pairing.Pool Bipartite.flip (col l r) stock → ℝ)
      (h : ∀ Q, H Q → f Q=g Q) : Probe.avg c f=Probe.avg c g := by
    let _ : Nonempty {Q : Pairing.Pool Bipartite.flip (col l r) stock // H Q} := ⟨⟨P,rfl⟩⟩
    change Probe.avg (Pins.after a (keep H)) f=Probe.avg (Pins.after a (keep H)) g
    rw [uniform_actual_history_fibre,uniform_actual_history_fibre]
    have h' : (fun Q : {Q : Pairing.Pool Bipartite.flip (col l r) stock // H Q} => f Q.val) =
        (fun Q => g Q.val) := funext fun Q => h Q.val Q.property
    rw [h']
  cases hz : z.todo with
  | nil =>
    rw [show (fun Q : Pairing.Pool Bipartite.flip (col l r) stock => f (actualNominalEvent v tape z (x,Q.val.mate x)))=(fun _ => f .idle) by
      funext Q; simp [actualNominalEvent,hz]]
    simp [markQueue,nominalRootRead,Response.SATGraph.avg_push,Probe.avg_const]
  | cons b t =>
    obtain ⟨s,d⟩ := b
    have hs : x=s := by
      have hz' : (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)).todo=(s,d)::t := hz
      simp only [x,next,scheduledSource,hz']
    have markhead : (markQueue tape ((s,d)::t)).head?.map Prod.fst=some (sideMark tape x) := by
      simp [markQueue,hs]
    have live : z.todo≠[] := by simp [hz]
    have hstock' := hstock live
    have fresh : x∉tracePins P.val next k :=
      actualQueue_source_fresh (macroOwnerOf v) (macroOwnerSockets v)
        (macroOwnerSockets_nodup v) (fun o s h => (macroOwnerSockets_mem_iff v o s).mp h)
        q hq dummy P.val k live
    have hre (Q : Pairing.Pool Bipartite.flip (col l r) stock) (hQ : H Q) :
        actualNominalEvent v tape z (x,Q.val.mate x) =
          if Q.val.Hole x then .abort else
            @ite (NominalEvent X u) (macroOwnerOf v (Q.val.mate x)∈z.owners)
              (@Finset.decidableMem (MacroOwner n u p) (fun a b => Classical.propDecidable (a=b))
                (macroOwnerOf v (Q.val.mate x)) z.owners) .abort
              (.got (!(sideMark tape x).1,tapeMacroPosition tape (Q.val.mate x))) := by
      have h := actualNominalEvent_live v tape q hq dummy P.val Q.val k hQ
      dsimp only at h
      change actualNominalEvent v tape z (x,Q.val.mate x) =
        (if z.todo=[] then .idle else if Q.val.Hole x then .abort else
          if macroOwnerOf v (Q.val.mate x)∈z.owners then .abort else .got (sideMark tape (Q.val.mate x))) at h
      rw [h]
      simp only [live,ite_false]
      split_ifs with hole old
      · rfl
      · rfl
      · rw [actualMate_oppositeMark G tape Q.val x hole]
        congr 2
        cases Q.val.mate x <;> rfl
    let wread (Q : Pairing.Pool Bipartite.flip (col l r) stock) : ℝ :=
      if Q.val.Hole x then f .abort else oldOwnerScore z.owners (macroOwnerOf v (Q.val.mate x))
        (f .abort) (f (.got (!(sideMark tape x).1,tapeMacroPosition tape (Q.val.mate x))))
    have hwread (Q : Pairing.Pool Bipartite.flip (col l r) stock) (hq : H Q) :
        f (actualNominalEvent v tape z (x,Q.val.mate x))=wread Q := by
      rw [hre Q hq]
      unfold wread oldOwnerScore
      split_ifs <;> rfl
    rw [c_congr _ wread hwread,markhead]
    simp only [nominalEventCharge,List.cons_ne_nil,ite_false]
    let geo : ℝ :=
      (stock (col l r x):ℝ)/Nat.card (UnseenColour (col l r) (tracePins P.val next k) (col l r x)) +
      ((blockedOpposite Bipartite.flip (col l r) x (tracePins P.val next k)).card:ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x) +
      ((z.owners.card*D:ℕ):ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x)
    let R := colorMarkBudget (fun z : X×Fin (u*3) => G.right z.1 z.2)
      (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q)
    let L := colorMarkBudget (fun z : X×Fin (u*3) => G.left z.1 z.2)
      (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q)
    have hR : 0≤colorMarkBudget (fun z : X×Fin (u*3) => G.right z.1 z.2)
        (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q) :=
      colorMarkBudget_nonneg_simple _ _ _
    have hL : 0≤colorMarkBudget (fun z : X×Fin (u*3) => G.left z.1 z.2)
        (empiricalMacroMarkLaw n (fun x i => (x,i)) tape) (rawMacroPositionLaw (b:=u*3) G.q) :=
      colorMarkBudget_nonneg_simple _ _ _
    have ha : (∃ src : Slot n (u*3),x=Sum.inl src) ∨ (∃ src : Slot n (u*3),x=Sum.inr src) := by
      cases x with
      | inl src => exact Or.inl ⟨src,rfl⟩
      | inr src => exact Or.inr ⟨src,rfl⟩
    rcases ha with ⟨src,hx⟩|⟨src,hx⟩
    · have h := actualClauseToVarMark_budget G tape P next k src hx fresh hstock'
        (macroOwnerOf v) z.owners D (fun o _ => (congrArg Finset.card (filter_same_decidable _ _ _ _)).le.trans (hdeg o))
        (fun z => f (.got (true,z))) (bad:=f .abort) (fun _ => h0 _) (fun _ => h1 _) (h0 _) (h1 _)
      have hslot : Probe.avg (nominalRootRead G (some (sideMark tape x))) f =
          Probe.avg (colorConditional (fun z : X×Fin (u*3) => G.right z.1 z.2)
            (rawMacroPositionLaw (b:=u*3) G.q) (l src)) (fun z => f (.got (true,z))) := by
        rw [hx,sideMark,nominalRootRead,Response.SATGraph.avg_push]
        rfl
      rw [hslot]
      refine le_trans (b:=geo+R) ?_ ?_
      · have hBit : (!(sideMark tape x).1)=true := by rw [hx]; rfl
        dsimp only at h
        simp only [wread,hBit]
        unfold oldOwnerScore
        exact h
      · change geo+R≤geo+(R+L)
        change 0≤L at hL
        linarith
    · have h := actualVarToClauseMark_budget G tape P next k src hx fresh hstock'
        (macroOwnerOf v) z.owners D (fun o _ => (congrArg Finset.card (filter_same_decidable _ _ _ _)).le.trans (hdeg o))
        (fun z => f (.got (false,z))) (bad:=f .abort) (fun _ => h0 _) (fun _ => h1 _) (h0 _) (h1 _)
      have hslot : Probe.avg (nominalRootRead G (some (sideMark tape x))) f =
          Probe.avg (colorConditional (fun z : X×Fin (u*3) => G.left z.1 z.2)
            (rawMacroPositionLaw (b:=u*3) G.q) (r src)) (fun z => f (.got (false,z))) := by
        rw [hx,sideMark,nominalRootRead,Response.SATGraph.avg_push]
        rfl
      rw [hslot]
      refine le_trans (b:=geo+L) ?_ ?_
      · have hBit : (!(sideMark tape x).1)=false := by rw [hx]; rfl
        dsimp only at h
        simp only [wread,hBit]
        unfold oldOwnerScore
        exact h
      · change geo+L≤geo+(R+L)
        change 0≤R at hR
        linarith

#print axioms nominalPhysicalActual_step
end Response.SATModel.EnergyBridge

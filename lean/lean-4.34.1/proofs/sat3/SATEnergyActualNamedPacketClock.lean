module

public import SATEnergyNamedPacketClock
public import SATEnergyPacketLiteralOrigin
public import SATEnergyWordTrialHard
@[expose] public section

/-! The actual and named packets have the same complete clauses and variable
incidences. Incomplete physical clauses may leave one or two reported ports;
they are deliberately not activated in the canonical clock. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

theorem RepairClockInput.mem_completeStoredVars {V C : Type} [Fintype C]
    (W : RepairClockInput V C) (seen : C → Fin 3 → Prop)
    (x : V) (h : x∈W.storedVars (W.completeSeen seen) ∅) :
    ∃ c j,W.active c ∧ seen c j ∧ (W.port c j).1=x := by
  unfold RepairClockInput.storedVars at h
  rw [empty_union] at h
  obtain ⟨c,hc,hk⟩ := mem_biUnion.mp h
  obtain ⟨j,_,he⟩ := mem_image.mp hk
  have ⟨ha,hs⟩ := (mem_filter.mp hc).2
  exact ⟨c,j,ha,hs j,he⟩

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

theorem visitNumber_lt_of_mem {V : Type} {l : List V} {x : V} (h : x∈l) :
    visitNumber l x<l.length := by
  unfold visitNumber
  exact List.idxOf_lt_length_of_mem h

def actualPacketSeen (w : repeatedPhysical hα G v hfit t)
    (tr : List (MacroSocket (t^400) u×MacroSocket (t^400) u))
    (c : Fin (t^400*u)) (j : Fin 3) : Prop :=
  let s := factoryClauseSocket t c j
  let M : MacroSocket (t^400) u → MacroSocket (t^400) u := w.2.val.mate
  (s,M s)∈tr ∨ (M s,s)∈tr

theorem actualPacketSeen_nonhole (w : repeatedPhysical hα G v hfit t)
    (tr : List (MacroSocket (t^400) u×MacroSocket (t^400) u))
    (hvalid : ∀ e∈tr,e.2=w.2.val.mate e.1 ∧ ¬w.2.val.Hole e.1)
    (c : Fin (t^400*u)) (j : Fin 3) (hs : actualPacketSeen hα G v hfit t w tr c j) :
    ¬w.2.val.Hole (factoryClauseSocket t c j) := by
  let s := factoryClauseSocket t c j
  let M : MacroSocket (t^400) u → MacroSocket (t^400) u := w.2.val.mate
  change (s,M s)∈tr ∨ (M s,s)∈tr at hs
  intro h
  have he : M s=s := w.2.val.mate_hole h
  obtain hs|hs := hs
  · exact (hvalid (s,M s) hs).2 h
  · rw [he] at hs
    exact (hvalid (s,s) hs).2 h

set_option maxHeartbeats 2800000 in
theorem actualPacket_clockView
    (w : repeatedPhysical hα G v hfit t) (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (tr : List (MacroSocket (t^400) u×MacroSocket (t^400) u))
    (names : List (MacroOwner (t^400) u p)) (anchor : MacroOwner (t^400) u p)
    (hvalid : ∀ e∈tr,e.2=w.2.val.mate e.1 ∧ ¬w.2.val.Hole e.1)
    (hNames : ∀ e∈tr,macroOwnerOf v e.1∈names ∧ macroOwnerOf v e.2∈names)
    (hard : Fin (population α u t) → Option Bool) (row : Fin (population α u t) → ℕ → Option Bool×Bool)
    (fb : Fin (population α u t) → Bool)
    (hardN : ℕ → Option Bool) (rowN : ℕ → ℕ → Option Bool×Bool) (fbN : ℕ → Bool)
    (agree : ∀ b : Fin (t^400)×Fin (u*3),
      (∃ e∈tr,e.1=Sum.inr b ∨ e.2=Sum.inr b) →
      let vid := visitNumber names (macroOwnerOf v (Sum.inr b))
      let x := macroNames (repeat_fits_population hα p u t hfit) (b.1,(v (finProdFinEquiv.symm b.2)).1)
      hardN vid=hard x ∧ (∀ k,rowN vid k=row x k) ∧ fbN vid=fb x) :
    let F := repeatedWordFactory hα G v hfit
    let W := factoryWithClock F t w hard row fb
    let P := namedLiteralPacket v (tr.map (namedPhysicalEdge v w.1.1 names))
    let seen := actualPacketSeen hα G v hfit t w tr
    ∃ I : RepairClockInput.View (W.storedClock (W.completeSeen seen) ∅)
       (RepairClockInput.packetClock P hardN rowN fbN),
      (∀ c,I.clauses c=visitNumber names (factoryClauseOwner t c.val)) ∧
      (∀ x,I.vars x<names.length) := by
  let F := repeatedWordFactory hα G v hfit
  let W := factoryWithClock F t w hard row fb
  let P := namedLiteralPacket v (tr.map (namedPhysicalEdge v w.1.1 names))
  let seen := actualPacketSeen hα G v hfit t w tr
  let cv := fun c => visitNumber names (factoryClauseOwner t c)
  let M : MacroSocket (t^400) u → MacroSocket (t^400) u := w.2.val.mate
  let vo : Fin (population α u t) → MacroOwner (t^400) u p :=
    physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor
  let vv := fun x => visitNumber names (vo x)
  have hC (c : Fin (t^400*u)) (j : Fin 3) (hs : seen c j) : factoryClauseOwner t c ∈ names := by
    change (factoryClauseSocket t c j,M (factoryClauseSocket t c j))∈tr ∨
      (M (factoryClauseSocket t c j),factoryClauseSocket t c j)∈tr at hs
    rcases hs with hs|hs
    · exact (factoryClauseSocket_owner v t c j) ▸ (hNames _ hs).1
    · exact (factoryClauseSocket_owner v t c j) ▸ (hNames _ hs).2
  have hinjC : Function.Injective (factoryClauseOwner (u:=u) (p:=p) t) := by
    intro c c' h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg (fun x : MacroOwner (t^400) u p => x.1) h)
      (Sum.inl.inj (congrArg (fun x : MacroOwner (t^400) u p => x.2) h))
  have hc : Set.InjOn cv {c | ∃ j,seen c j} := by
    rintro c ⟨j,hj⟩ c' ⟨j',hj'⟩ he
    exact hinjC (visitNumber_inj_on names (hC c j hj) (hC c' j' hj') he)
  have hAct (c : Fin (t^400*u)) (hs : ∀ j,seen c j) : W.active c := by
    intro j
    exact actualFactory_port_used_of_not_hole F t w hw c j
      (actualPacketSeen_nonhole hα G v hfit t w tr hvalid c j (hs j))
  have hF (c : Fin (t^400*u)) (j : Fin 3) (ha : W.active c) (hs : seen c j) :
      ((cv c,j),(vv (W.port c j).1,(W.port c j).2))∈P :=
    actualFactory_literal_in_packet hα G v hfit t w hw c j (ha j) tr names anchor hs
  have hR (k : ℕ) (j : Fin 3) (z : ℕ × Bool) (hp : ((k,j),z)∈P) :
      ∃ c : Fin (t^400*u),cv c=k ∧ seen c j ∧ z=(vv (W.port c j).1,(W.port c j).2) := by
    obtain ⟨c,i,_,hs,he⟩ :=
      actualFactory_packet_literal_origin hα G v hfit t w hw tr names anchor hvalid ((k,j),z) hp
    have he' : ((k,j),z)=((cv c,i),(vv (W.port c i).1,(W.port c i).2)) := he
    have hij := congrArg (fun z : NamedLiteral => z.1.2) he'
    change j=i at hij
    subst i
    refine ⟨c,(congrArg (fun z : NamedLiteral => z.1.1) he').symm,hs,?_⟩
    exact congrArg (fun z : NamedLiteral => z.2) he'
  have known (x : Fin (population α u t)) (hx : x∈W.storedVars (W.completeSeen seen) ∅) :
      ∃ b : Fin (t^400)×Fin (u*3),
        (∃ e∈tr,e.1=Sum.inr b ∨ e.2=Sum.inr b) ∧
        x=macroNames (repeat_fits_population hα p u t hfit) (b.1,(v (finProdFinEquiv.symm b.2)).1) := by
    obtain ⟨c,j,ha,hs,he⟩ := RepairClockInput.mem_completeStoredVars W seen x hx
    obtain ⟨b,hb,hl⟩ := actualFactory_filled_port hα G v hfit t w hw c j (ha j)
    have hs' : (factoryClauseSocket t c j,M (factoryClauseSocket t c j))∈tr ∨
      (M (factoryClauseSocket t c j),factoryClauseSocket t c j)∈tr := hs
    change M (factoryClauseSocket t c j)=Sum.inr b at hb
    rw [hb] at hs'
    refine ⟨b,?_,he.symm.trans (congrArg (fun z : Fin (population α u t)×Bool => z.1) hl)⟩
    rcases hs' with hs'|hs'
    · exact ⟨_,hs',Or.inr rfl⟩
    · exact ⟨_,hs',Or.inl rfl⟩
  have hV (x : Fin (population α u t)) (hx : x∈W.storedVars (W.completeSeen seen) ∅) :
      vo x∈names := by
    obtain ⟨b,⟨e,he,hside⟩,hb⟩ := known x hx
    have hvo : vo x=macroOwnerOf v (Sum.inr b) :=
      (congrArg vo hb).trans (physicalVarOwner_names t _ anchor (b.1,(v (finProdFinEquiv.symm b.2)).1))
    rw [hvo]
    rcases hside with h|h
    · rw [← h]; exact (hNames e he).1
    · rw [← h]; exact (hNames e he).2
  have hv : Set.InjOn vv {x | x∈W.storedVars (W.completeSeen seen) ∅} := by
    intro x hx y hy hxy
    obtain ⟨b,_,eb⟩ := known x hx
    obtain ⟨b',_,eb'⟩ := known y hy
    have he := visitNumber_inj_on names (hV x hx) (hV y hy) hxy
    have eO : vo x=macroOwnerOf v (Sum.inr b) :=
      (congrArg vo eb).trans (physicalVarOwner_names t _ anchor _)
    have eO' : vo y=macroOwnerOf v (Sum.inr b') :=
      (congrArg vo eb').trans (physicalVarOwner_names t _ anchor _)
    change vo x=vo y at he
    rw [eO,eO'] at he
    have hj := Sum.inr.inj (congrArg (fun z : MacroOwner (t^400) u p => z.2) he)
    have hi := congrArg (fun z : MacroOwner (t^400) u p => z.1) he
    exact eb.trans ((congrArg (macroNames (repeat_fits_population hα p u t hfit)) (Prod.ext hi hj)).trans eb'.symm)
  have hMarks (x : Fin (population α u t)) (hx : x∈W.storedVars (W.completeSeen seen) ∅) :
      hardN (vv x)=W.hard x ∧ (∀ k,rowN (vv x) k=W.row x k) ∧ fbN (vv x)=W.fallback x := by
    obtain ⟨b,hs,eb⟩ := known x hx
    have he : vo x=macroOwnerOf v (Sum.inr b) :=
      (congrArg vo eb).trans (physicalVarOwner_names t _ anchor (b.1,(v (finProdFinEquiv.symm b.2)).1))
    change hardN (visitNumber names (vo x))=hard x ∧
      (∀ k,rowN (visitNumber names (vo x)) k=row x k) ∧ fbN (visitNumber names (vo x))=fb x
    rw [he,eb]; exact agree b hs
  refine ⟨RepairClockInput.packetClockView W P cv vv seen hF hR hc hAct hardN rowN fbN hv
    (fun x hx => (hMarks x hx).1) (fun x hx => (hMarks x hx).2.1)
    (fun x hx => (hMarks x hx).2.2),fun _ => rfl,fun x => visitNumber_lt_of_mem (hV x.val x.property)⟩

#print axioms actualPacketSeen_nonhole
#print axioms actualPacket_clockView
end Response.SATModel.EnergyBridge
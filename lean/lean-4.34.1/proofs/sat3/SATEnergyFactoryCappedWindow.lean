module

public import SATEnergyFormulaPhysicalPorts
public import SATEnergyCappedBallsLive
public import SATEnergyMacroRootQueue
@[expose] public section

/-! On a good, nonaborting real factory window the entire capped formula
dependency ball is actually read, with no use of the arbitrary completion. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

def physicalVarOwner (hn : t^400*p≤population α u t) (anchor : MacroOwner (t^400) u p)
    (x : Fin (population α u t)) : MacroOwner (t^400) u p :=
  if h : ∃ y : Fin (t^400)×Fin p,macroNames hn y=x then
    ((Classical.choose h).1,Sum.inr (Classical.choose h).2) else anchor

omit [NeZero u] in
theorem physicalVarOwner_names (hn : t^400*p≤population α u t) (anchor : MacroOwner (t^400) u p)
    (y : Fin (t^400)×Fin p) :
    physicalVarOwner t hn anchor (macroNames hn y)=(y.1,Sum.inr y.2) := by
  let h : ∃ z : Fin (t^400)×Fin p,macroNames hn z=macroNames hn y := ⟨y,rfl⟩
  unfold physicalVarOwner
  rw [dite_eq_left h,(macroNames hn).injective (Classical.choose_spec h)]

set_option maxHeartbeats 1800000 in
theorem factoryClock_ball_in_live_read
    (w : repeatedPhysical hα G v hfit t) (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (hard : Fin (population α u t) → Option Bool) (row : Fin (population α u t) → ℕ → Option Bool×Bool)
    (fallback : Fin (population α u t) → Bool) (caps : List ℕ)
    (i : Fin (t^400)) (j : Fin u) (dummy : MacroSocket (t^400) u) (L : ℕ)
    (hL : queuePotential (max 3 (u*3)) (macroClauseRoot v i j (2*caps.sum+2))≤L)
    (good : LiteralNoAbort (macroOwnerOf v) (macroOwnerSockets v) (macroClauseRoot v i j (2*caps.sum+2))
      dummy w.2.val L)
    (hactive : (factoryWithClock (repeatedWordFactory hα G v hfit) t w hard row fallback).active
      (finProdFinEquiv (i,j))) :
    let q := macroClauseRoot v i j (2*caps.sum+2)
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let tr := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace w.2.val next L)
    let W := factoryWithClock (repeatedWordFactory hα G v hfit) t w hard row fallback
    ∀ k : Fin 3, ∀ e∈W.clauseBall (W.port (finProdFinEquiv (i,j)) k).1 caps.sum,
      ∀ s : Fin 3,
      let x := factoryClauseSocket t e s
      (x,w.2.val.mate x)∈tr ∨ (w.2.val.mate x,x)∈tr := by
  let F := repeatedWordFactory hα G v hfit
  let W := factoryWithClock F t w hard row fallback
  let root := finProdFinEquiv (i,j)
  let q := macroClauseRoot v i j (2*caps.sum+2)
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let tr := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace w.2.val next L)
  let hn := repeat_fits_population hα p u t hfit
  let vOwn := physicalVarOwner t hn (i,Sum.inl j)
  have hh (c : Fin (t^400*u)) (hc : W.active c) (k : Fin 3) :
      macroOwnerOf v (w.2.val.mate (factoryClauseSocket t c k)) = vOwn (W.port c k).1 := by
    obtain ⟨y,hy,hy'⟩ := actualFactory_filled_port hα G v hfit t w hw c k (hc k)
    change (wordFactoryFormula F t w c k)=_ at hy'
    change macroOwnerOf v (w.2.val.mate (factoryClauseSocket t c k)) =
      vOwn (wordFactoryFormula F t w c k).1
    rw [hy,hy']
    exact (physicalVarOwner_names t hn (i,Sum.inl j) (y.1,(v (finProdFinEquiv.symm y.2)).1)).symm
  have hc : ∀ x∈macroOwnerSockets v (factoryClauseOwner t root),
      portCovered (macroOwnerOf v) (macroOwnerSockets v) w.2.val.mate tr (2*caps.sum+2) x := by
    intro x hx
    have hr : factoryClauseOwner (p:=p) t root=(i,Sum.inl j) := by
      simp only [root,factoryClauseOwner,Equiv.symm_apply_apply]
    rw [hr] at hx
    apply actual_drained_active_coverage (macroOwnerOf v) (macroOwnerSockets v)
      (max 3 (u*3)) (macroOwnerSockets_len v) q dummy w.2.val hL good (x,2*caps.sum+2)
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  change ∀ k : Fin 3, ∀ e∈W.clauseBall (W.port root k).1 caps.sum, ∀ s : Fin 3,
    (factoryClauseSocket t e s,w.2.val.mate (factoryClauseSocket t e s))∈tr ∨
      (w.2.val.mate (factoryClauseSocket t e s),factoryClauseSocket t e s)∈tr
  intro k e he
  exact clauseBall_all_ports_covered (macroOwnerOf v) (macroOwnerSockets v) w.2.val.mate W
    (factoryClauseOwner t) vOwn (factoryClauseSocket t) (factoryClauseSocket_owner v t) hh
    w.2.val.mate_mate (fun s => (macroOwnerSockets_mem_iff v _ s).mpr rfl) root hactive k caps.sum tr hc he

#print axioms physicalVarOwner_names
#print axioms factoryClock_ball_in_live_read
end Response.SATModel.EnergyBridge

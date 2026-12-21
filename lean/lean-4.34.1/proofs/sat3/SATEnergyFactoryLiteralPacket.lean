module

public import SATEnergyNamedLiteralRows
public import SATEnergyFactoryRootStored
public import SATEnergyLiveEdgeNames
@[expose] public section

/-! A filled original literal read in the live window appears with its actual
variable and sign in the canonical finite packet, independently of traversal
orientation. This is a forward half of the stored-view identification. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

def namedLiteralPacket {X : Type} {p u : ℕ} (v : Inventory p u)
    (edges : List (NamedMarkEdge X u)) : Finset NamedLiteral :=
  (edges.filterMap (namedLiteralOf v)).toFinset

set_option maxHeartbeats 1900000 in
theorem actualFactory_literal_in_packet (w : repeatedPhysical hα G v hfit t)
    (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (c : Fin (t^400*u)) (j : Fin 3)
    (h : (c,j)∉(factoryPhysicalOpen (repeatedWordFactory hα G v hfit) t w).1.val)
    (tr : List (MacroSocket (t^400) u×MacroSocket (t^400) u))
    (names : List (MacroOwner (t^400) u p)) (anchor : MacroOwner (t^400) u p)
    (recorded : let x := factoryClauseSocket t c j
      (x,w.2.val.mate x)∈tr ∨ (w.2.val.mate x,x)∈tr) :
    let F := repeatedWordFactory hα G v hfit
    let lab := wordFactoryFormula F t w c j
    let vo := physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor lab.1
    ((visitNumber names (factoryClauseOwner t c),j),(visitNumber names vo,lab.2)) ∈
      namedLiteralPacket v (tr.map (namedPhysicalEdge v w.1.1 names)) := by
  let F := repeatedWordFactory hα G v hfit
  let rename := layout3 (t^400) u
  let a := rename.symm (c,j)
  let lab := wordFactoryFormula F t w c j
  let vOwn := physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor
  obtain ⟨b,hb,hl⟩ := actualFactory_filled_port hα G v hfit t w hw c j h
  change (wordFactoryFormula F t w c j)=_ at hl
  have hs : (finProdFinEquiv.symm a.2).2=j := by
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective c
    have H : rename.symm (finProdFinEquiv (i,k),j)=(i,finProdFinEquiv (k,j)) := by
      rw [← layout3_apply,Equiv.symm_apply_apply]
    rw [show a=rename.symm (finProdFinEquiv (i,k),j) from rfl,H,Equiv.symm_apply_apply]
  have hc : macroOwnerOf v (Sum.inl a)=factoryClauseOwner t c :=
    factoryClauseSocket_owner v t c j
  have ho : vOwn lab.1=macroOwnerOf v (Sum.inr b) := by
    change physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor (wordFactoryFormula F t w c j).1=_
    rw [hl]
    exact physicalVarOwner_names t _ anchor (b.1,(v (finProdFinEquiv.symm b.2)).1)
  have hsign : lab.2=(v (finProdFinEquiv.symm b.2)).2 := congrArg (fun z : Fin (PhysicalN F t)×Bool => z.2) hl
  change (Sum.inl a,w.2.val.mate (factoryClauseSocket t c j))∈tr ∨
    (w.2.val.mate (factoryClauseSocket t c j),Sum.inl a)∈tr at recorded
  rw [hb] at recorded
  change ((visitNumber names (factoryClauseOwner t c),j),(visitNumber names (vOwn lab.1),lab.2)) ∈ _
  rw [ho,hsign,← hc,← hs]
  unfold namedLiteralPacket
  apply List.mem_toFinset.mpr
  rcases recorded with h|h
  · apply List.mem_filterMap.mpr
    exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,namedLiteralOf_actualLeftRight v w.1.1 names a b⟩
  · apply List.mem_filterMap.mpr
    exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,namedLiteralOf_actualRightLeft v w.1.1 names a b⟩

#print axioms actualFactory_literal_in_packet
end Response.SATModel.EnergyBridge

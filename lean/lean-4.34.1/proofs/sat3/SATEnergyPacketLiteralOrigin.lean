module

public import SATEnergyFactoryLiteralPacket
public import SATEnergyActualUsedPorts
@[expose] public section

/-! Every canonical literal comes from a real used clause port. Ordinary,
inactive clauses cannot be introduced by reading a physical transcript. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {α : ℝ} {A X D : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype D]
variable {u p : ℕ} [NeZero u] (hα : 0<α)
variable (G : Garden A X D (u*3)) (v : Inventory p u) (hfit : (p:ℝ)*α≤u)
variable (t : ℕ)

theorem namedLiteralPacket_elim {X : Type} {n u p : ℕ}
    (v : Inventory p u) (tape : Fin n → X)
    (tr : List (MacroSocket n u×MacroSocket n u)) (names : List (MacroOwner n u p))
    (x : NamedLiteral)
    (hx : x ∈ namedLiteralPacket v (tr.map (namedPhysicalEdge v tape names))) :
    ∃ a b : Fin n×Fin (u*3),
      (((Sum.inl a,Sum.inr b) : MacroSocket n u×MacroSocket n u)∈tr ∨
        (Sum.inr b,Sum.inl a)∈tr) ∧
      x=((visitNumber names (macroOwnerOf v (Sum.inl a)),(finProdFinEquiv.symm a.2).2),
         (visitNumber names (macroOwnerOf v (Sum.inr b)),(v (finProdFinEquiv.symm b.2)).2)) := by
  obtain ⟨z,hz,hs⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨⟨s,r⟩,hm,rfl⟩ := List.mem_map.mp hz
  cases s with
  | inl a =>
    cases r with
    | inl b => change (none : Option NamedLiteral)=some x at hs; contradiction
    | inr b => exact ⟨a,b,Or.inl hm,(Option.some.inj
        ((namedLiteralOf_actualLeftRight v tape names a b).symm.trans hs)).symm⟩
  | inr b =>
    cases r with
    | inl a => exact ⟨a,b,Or.inr hm,(Option.some.inj
        ((namedLiteralOf_actualRightLeft v tape names a b).symm.trans hs)).symm⟩
    | inr a => change (none : Option NamedLiteral)=some x at hs; contradiction

omit [NeZero u] in
theorem factoryClauseSocket_surj (a : Fin (t^400)×Fin (u*3)) :
    ∃ (c : Fin (t^400*u)) (j : Fin 3),
      factoryClauseSocket t c j=Sum.inl a ∧ j=(finProdFinEquiv.symm a.2).2 := by
  obtain ⟨⟨k,j⟩,hj⟩ := finProdFinEquiv.surjective a.2
  refine ⟨finProdFinEquiv (a.1,k),j,?_,?_⟩
  · unfold factoryClauseSocket
    rw [← layout3_apply,Equiv.symm_apply_apply,hj]
  · rw [← hj,Equiv.symm_apply_apply]

set_option maxHeartbeats 2200000 in
theorem actualFactory_packet_literal_origin (w : repeatedPhysical hα G v hfit t)
    (hw : typedFit (repeatedWordFactory hα G v hfit) t w)
    (tr : List (MacroSocket (t^400) u×MacroSocket (t^400) u))
    (names : List (MacroOwner (t^400) u p)) (anchor : MacroOwner (t^400) u p)
    (hvalid : ∀ e∈tr,e.2=w.2.val.mate e.1 ∧ ¬w.2.val.Hole e.1)
    (x : NamedLiteral)
    (hx : x ∈ namedLiteralPacket v (tr.map (namedPhysicalEdge v w.1.1 names))) :
    let F := repeatedWordFactory hα G v hfit
    ∃ (c : Fin (t^400*u)) (j : Fin 3),
      let s := factoryClauseSocket t c j
      let lab := wordFactoryFormula F t w c j
      let vo := physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor lab.1
      (c,j) ∉ (factoryPhysicalOpen F t w).1.val ∧
      ((s,w.2.val.mate s)∈tr ∨ (w.2.val.mate s,s)∈tr) ∧
      x=((visitNumber names (factoryClauseOwner t c),j),(visitNumber names vo,lab.2)) := by
  obtain ⟨a,b,hab,hr⟩ := namedLiteralPacket_elim v w.1.1 tr names x hx
  obtain ⟨c,j,hc,hj⟩ := factoryClauseSocket_surj t a
  let M : MacroSocket (t^400) u → MacroSocket (t^400) u := w.2.val.mate
  let H : MacroSocket (t^400) u → Prop := w.2.val.Hole
  have hactual : M (Sum.inl a)=Sum.inr b ∧ ¬H (Sum.inl a) := by
    rcases hab with hf|hf
    · obtain ⟨he,hole⟩ := hvalid _ hf
      exact ⟨he.symm,hole⟩
    · obtain ⟨he,hole⟩ := hvalid _ hf
      have he' : M (Sum.inl a)=Sum.inr b := by
        change Sum.inl a=M (Sum.inr b) at he
        exact (congrArg M he).trans (w.2.val.mate_mate _)
      refine ⟨he',fun hz => ?_⟩
      have heq : M (Sum.inl a)=Sum.inl a := w.2.val.mate_hole hz
      cases heq.symm.trans he'
  have hnh : ¬H (factoryClauseSocket t c j) := by rw [hc]; exact hactual.2
  have hu := actualFactory_port_used_of_not_hole (repeatedWordFactory hα G v hfit) t w hw c j hnh
  refine ⟨c,j,hu,?_,?_⟩
  · change (factoryClauseSocket t c j,M (factoryClauseSocket t c j))∈tr ∨
      (M (factoryClauseSocket t c j),factoryClauseSocket t c j)∈tr
    rw [hc,hactual.1]; exact hab
  · obtain ⟨y,hy,hl⟩ := actualFactory_filled_port hα G v hfit t w hw c j hu
    have hY : y=b := Sum.inr.inj (hy.symm.trans ((congrArg M hc).trans hactual.1))
    have hOwner := factoryClauseSocket_owner v t c j
    rw [hc] at hOwner
    let F := repeatedWordFactory hα G v hfit
    let lab : Fin (population α u t)×Bool := wordFactoryFormula F t w c j
    have ht : lab =
        (macroNames (repeat_fits_population hα p u t hfit) (y.1,(v (finProdFinEquiv.symm y.2)).1),
          (v (finProdFinEquiv.symm y.2)).2) := hl
    change x=((visitNumber names (factoryClauseOwner t c),j),
      (visitNumber names (physicalVarOwner t (repeat_fits_population hα p u t hfit) anchor lab.1),lab.2))
    rw [ht,hY,physicalVarOwner_names,← hOwner,hj]
    exact hr

#print axioms namedLiteralPacket_elim
#print axioms actualFactory_packet_literal_origin
end Response.SATModel.EnergyBridge
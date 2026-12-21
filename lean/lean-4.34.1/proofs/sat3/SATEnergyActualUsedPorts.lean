module

public import SATEnergyFormulaPhysicalPorts
@[expose] public section

/-! A found left literal in the actual matched graph is genuinely a used slot
of the original open formula. This is the other direction of the interface
with the physical mating law. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {I A : Type} [Fintype I] {h : ℕ}

theorem actualMatched_left_used (l r : I → A)
    (P : Pairing Bipartite.flip (col l r)) (G : OpenGraph I h)
    (hshow : exhibit G=Bipartite.visible l r P) (x : I) (hx : ¬P.Hole (Sum.inl x)) :
    x∉G.1.val := by
  have he := P.adj_mate hx
  cases h' : P.mate (Sum.inl x) with
  | inl y =>
    rw [h'] at he
    have hh := congrArg (fun z : Bool×A => z.1) (P.typed he)
    change false=true at hh
    contradiction
  | inr y =>
    rw [h'] at he
    have hv : (Sum.inl x,Sum.inr y) ∈ Bipartite.visible l r P := ⟨he,rfl⟩
    rw [← hshow] at hv
    obtain ⟨z,hz⟩ := hv
    have hz' := Sum.inl.inj (congrArg Prod.fst hz)
    exact hz' ▸ z.property

variable {α : ℝ} (F : PaperFactory α) (t : ℕ)

theorem actualFactory_port_used_of_not_hole (w : FactoryPhysical F t) (hfit : typedFit F t w)
    (c : Fin (PhysicalM F t)) (j : Fin 3)
    (hx : ¬ w.2.val.Hole (Sum.inl ((layout3 (t^400) F.u).symm (c,j)))) :
    (c,j) ∉ (factoryPhysicalOpen F t w).1.val := by
  let rename := layout3 (t^400) F.u
  let _ := Garden.sample_graph (b:=F.u*3) t
  let l := book (n:=t^400) F.sampler.left
  let r := book (n:=t^400) F.sampler.right
  let G := physicalBaseGraph l r (h:=t^300) w
  let x := rename.symm (c,j)
  have he := actualMatched_left_used (l w.1.1) (r w.1.1) w.2.val G
    (factoryPhysical_fitted F t w hfit) x hx
  let u : Used G.1 := ⟨x,he⟩
  have hh := (moveUsed rename G.1 u).property
  change rename x ∉ (factoryPhysicalOpen F t w).1.val at hh
  rw [rename.apply_symm_apply] at hh
  exact hh

#print axioms actualFactory_port_used_of_not_hole
end Response.SATModel.EnergyBridge

module

public import SATEnergyFactoryMarkedCounts
public import SATEnergyPhysicalColourFibres
public import Response.ERLower.SafeWords
@[expose] public section

/-!
# Original uniform clause picks a genuine root word from the factory tape

The root is uniform in the original clause label space, before seeing
any matched edges or clock marks. On averaging the **ordinary** physical
law, a function of its macro-word and its literal local clause position
is exactly evaluated under the prescribed macro law and a uniform
clause position, without an empirical approximation.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

theorem uniform_product_exact {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    Probe.uniform (I×J)=Response.SATGraph.cross (Probe.uniform I) (Probe.uniform J) := by
  apply Response.SATGraph.law_weights
  intro z
  simp [Probe.uniform,Response.SATGraph.cross,Response.SATGraph.joint,Fintype.card_prod,mul_inv_rev,mul_comm]

theorem original_uniformClauseWord {α : ℝ} (F : PaperFactory α) (t : ℕ)
    [NeZero (t^400)] (f : F.X → Fin F.u → ℝ) :
    letI : NeZero (t^400*F.u) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    Probe.avg (factoryPhysicalLaw F t) (fun w =>
      Probe.avg (Probe.uniform (Fin (t^400*F.u))) (fun c =>
        let z := finProdFinEquiv.symm c
        f (w.1.1 z.1) z.2)) =
      Probe.avg F.sampler.q (fun x => Probe.avg (Probe.uniform (Fin F.u)) (f x)) := by
  dsimp only
  let e : Fin (t^400*F.u) ≃ Fin (t^400)×Fin F.u := finProdFinEquiv.symm
  have h1 (w : FactoryPhysical F t) :
      Probe.avg (Probe.uniform (Fin (t^400*F.u))) (fun c => f (w.1.1 (e c).1) (e c).2) =
      Probe.avg (Probe.uniform (Fin (t^400)×Fin F.u)) (fun ij => f (w.1.1 ij.1) ij.2) :=
    uniform_avg_equiv e (fun ij => f (w.1.1 ij.1) ij.2)
  change Probe.avg (factoryPhysicalLaw F t) (fun w =>
      Probe.avg (Probe.uniform (Fin (t^400*F.u))) (fun c => f (w.1.1 (e c).1) (e c).2))=_
  simp_rw [h1]
  have hx := factoryPhysical_macro_avg F t (fun tape => 
    Probe.avg (Probe.uniform (Fin (t^400)×Fin F.u)) (fun ij => f (tape ij.1) ij.2))
  rw [hx]
  rw [Probe.swap]
  have hi (ij : Fin (t^400)×Fin F.u) :
      Probe.avg (Probe.iid F.sampler.q (Fin (t^400))) (fun tape => f (tape ij.1) ij.2) =
        Probe.avg F.sampler.q (fun x => f x ij.2) :=
    Response.ERLower.avg_iid_coordinate F.sampler.q ij.1 (fun x => f x ij.2)
  simp_rw [hi]
  rw [uniform_product_exact,Response.SATGraph.cross,Response.SATGraph.avg_joint]
  change (Probe.avg (Probe.uniform (Fin (t^400))) (fun _ =>
    Probe.avg (Probe.uniform (Fin F.u)) (fun j => Probe.avg F.sampler.q (fun x => f x j)))) = _
  rw [Probe.avg_const]
  exact Probe.swap (Probe.uniform (Fin F.u)) F.sampler.q (fun j x => f x j)

#print axioms original_uniformClauseWord
end Response.SATModel.EnergyBridge

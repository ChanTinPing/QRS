module

public import SATEnergyHiddenBase
public import Response.SATGraph.PaperFactory
@[expose] public section

/-!
# The actual PaperFactory's law, including cap, fallback and reindexing

There is one hidden word/physical matching law for the released graph
kernel, not a different feasible-only model. This file identifies it
exactly under the public tag and port-address projection. Bad requests
retain the same decoder fallback used by the entropy proof.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph
open Response.SATGraph.Bipartite Response.SATGraph.Slate

variable {α : ℝ}

abbrev FactorySlots (F : PaperFactory α) (t : ℕ) := Slot (t^400) (F.u*3)

def FactoryTapeLength (F : PaperFactory α) (t : ℕ) := t^400*(F.u*3)-t^300

abbrev FactoryPhysical (F : PaperFactory α) (t : ℕ) :=
  BasePhysical (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) (FactoryTapeLength F t)

def factoryPhysicalLaw (F : PaperFactory α) (t : ℕ) : Probe.Law (FactoryPhysical F t) :=
  physicalBaseLaw (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right)
    (Probe.iid F.sampler.q (Fin (t^400))) F.sampler.p (FactoryTapeLength F t)

def factoryPhysicalTag (F : PaperFactory α) (t : ℕ) (w : FactoryPhysical F t) : F.Tag t :=
  F.sampler.tag ∘ w.1.1

def factoryPhysicalOpen (F : PaperFactory α) (t : ℕ) (w : FactoryPhysical F t) :
    OpenGraph (Ports (t^400*F.u)) (t^300) :=
  letI : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
  moveGraph (layout3 (t^400) F.u)
    (physicalBaseGraph (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w)

set_option maxHeartbeats 600000 in
theorem factoryPhysical_exact (F : PaperFactory α) (t : ℕ) :
    Response.SATGraph.push (factoryPhysicalLaw F t)
      (fun w => (factoryPhysicalTag F t w,factoryPhysicalOpen F t w)) =
    Response.SATGraph.joint (F.tags t) (F.graph t) := by
  let _ : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
  let ports := layout3 (t^400) F.u
  let l : (Fin (t^400) → F.X) → FactorySlots F t → F.A := book F.sampler.left
  let r : (Fin (t^400) → F.X) → FactorySlots F t → F.A := book F.sampler.right
  let q : Probe.Law (Fin (t^400) → F.X) := Probe.iid F.sampler.q (Fin (t^400))
  let showTag : (Fin (t^400) → F.X) → F.Tag t := fun z => F.sampler.tag ∘ z
  have hTag : F.tags t = Response.SATGraph.push q showTag := by
    unfold PaperFactory.tags Garden.publicLaw q showTag
    exact (Response.SATGraph.push_iid F.sampler.q F.sampler.tag).symm
  let W : Probe.Law (F.Tag t × OpenGraph (FactorySlots F t) (t^300)) :=
    Response.SATGraph.joint (Response.SATGraph.push q showTag)
      (readKernel l r q F.sampler.p showTag (FactoryTapeLength F t) (t^300))
  apply Response.SATGraph.law_ext
  intro f
  let g : F.Tag t × OpenGraph (FactorySlots F t) (t^300) → ℝ :=
    fun z => f (z.1,moveGraph ports z.2)
  have hL : Probe.avg (Response.SATGraph.push (factoryPhysicalLaw F t)
      (fun w => (factoryPhysicalTag F t w,factoryPhysicalOpen F t w))) f = Probe.avg W g := by
    unfold W readKernel
    rw [Response.SATGraph.expose]
    simp only [Response.SATGraph.avg_push,factoryPhysicalLaw,physicalBaseLaw,avg_stacked,
      factoryPhysicalTag,factoryPhysicalOpen,baseGraph,screen,Response.SATGraph.avg_mix,
      sample,Response.SATGraph.avg_joint,physicalBaseGraph,g,l,r,q,showTag,ports]
  have hR : Probe.avg (Response.SATGraph.joint (F.tags t) (F.graph t)) f = Probe.avg W g := by
    unfold W
    rw [Response.SATGraph.avg_joint,Response.SATGraph.avg_joint,hTag]
    simp only [PaperFactory.graph,Garden.sampleGraph,Garden.graphLaw,Response.SATGraph.avg_push]
    rfl
  exact hL.trans hR.symm

theorem factoryPhysical_fitted (F : PaperFactory α) (t : ℕ) (w : FactoryPhysical F t)
    (hw : fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w.1) :
    let _ : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
    exhibit (physicalBaseGraph (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) (h := t^300) w) =
      Bipartite.visible (book (n := t^400) F.sampler.left w.1.1) (book (n := t^400) F.sampler.right w.1.1) w.2.val := by
  let _ : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
  apply physicalBase_fitted _ _ _ _ _ _ hw
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,FactoryTapeLength]
  symm
  exact Nat.sub_add_cancel (Garden.samples_fit (b := F.u*3) t)

theorem factoryPhysical_reject (F : PaperFactory α) (t : ℕ) :
    Probe.avg (factoryPhysicalLaw F t) (fun w =>
      if fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w.1 then 0 else 1) =
      F.sampler.reject (t^400) (FactoryTapeLength F t) :=
  physicalBase_bad _ _ _ _ _

#print axioms factoryPhysical_exact
#print axioms factoryPhysical_fitted
#print axioms factoryPhysical_reject
end Response.SATModel.EnergyBridge

module

public import SATEnergyRedrawLocal
public import SATEnergyRedrawSites
@[expose] public section

/-! Factor the literal whole-macro density, before taking any integral.
The public tag is a singleton on the adopted redraw sampler. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
open Response.SATGraph.Bipartite Response.SATGraph.Bipartite.Stage
namespace Response.SATModel.ReverseReport
variable {X A : Type} [Fintype X] [Fintype A] {h : ℕ}
theorem raw_add_scalar (C : Batch A X PUnit h) (a : C.Part) (p : Probe.Law A)
    (q : Fin h → SimplexRow A) :
    (addPacket C a).scalar p q =
      avg C.μ (fun z => ∏ i, (q i).val (C.word z i).2 / p.w (C.word z i).2) := by
  rw [← single_tag C.μ C.tag a]
  apply congrArg (avg (inCell C.μ C.tag a))
  funext z
  simp only [addPacket,normalizer, Function.comp_apply, Bipartite.flip,
    div_eq_mul_inv,mul_comm,prod_mul_distrib,prod_inv_distrib]

end Response.SATModel.ReverseReport
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport
set_option maxHeartbeats 800000

variable {Y : Type} [Fintype Y] (s : Frame Y)

def flat : (Σ o : s.Site, Fin (s.n o)) ≃ Fin (s.u*3+s.u*3) :=
  s.addr.trans (layout _)

def blockZ (o : s.Site) : (Fin (s.n o) → SimplexRow s.colours) → ℝ :=
  localZ (newSample s).garden.p (Probe.uniform s.Fresh) (s.letter o)

theorem block_scalar (a : (newSample s).garden.extra.Part)
    (q : Fin (s.u*3+s.u*3) → SimplexRow s.colours) :
    (addPacket (newSample s).garden.extra a).scalar (newSample s).garden.p q =
      ∏ o : s.Site, s.blockZ o (fun k => q (s.flat ⟨o,k⟩)) := by
  rw [raw_add_scalar]
  let f := fun (i : Slate.At (s.u*3)) (x : s.colours) =>
    (q (layout _ i)).val x / (newSample s).garden.p.w x
  refine Eq.trans ?_ (s.observed_prod f)
  refine congrArg (avg (newSample s).garden.q) (funext ?_)
  intro z
  rw [← Equiv.prod_comp (layout (s.u*3)) (fun i =>
    (q i).val ((newSample s).garden.extra.word z i).2 /
      (newSample s).garden.p.w ((newSample s).garden.extra.word z i).2)]
  apply prod_congr rfl
  intro i _
  simp only [Garden.extra, batch, bundle, Equiv.symm_apply_apply]
  rfl

#print axioms block_scalar
end Response.SATModel.EnergyBridge.WindowTrace.Frame

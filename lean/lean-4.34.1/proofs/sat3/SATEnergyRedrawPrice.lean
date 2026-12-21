module

public import SATEnergyRedrawProduct
public import SATEnergyRedrawBlocks
@[expose] public section

/-! A macro likelihood factors as a product of normalized owner likelihoods;
its entropy therefore adds. Applies also to the edge packet, viewed as
two sockets of one colour per block. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
open Response.SATGraph.Slate Response.SATGraph.Bipartite Response.SATGraph.Bipartite.Stage
namespace Response.SATModel.ReverseReport

variable {I X U A : Type} [Fintype I] [Fintype X] [Fintype A] [Fintype U]
    {h : ℕ} (P : Packet (Bool × A) U h) (p : Probe.Law A) (hp : ∀ a,0 < p.w a)
    (v : ReportLaw A) (hv : ReportLaw.Bary p v) (c : Fin h → Bool)
    (n : I → ℕ) (a : (Σ i, Fin (n i)) ≃ Fin h)
    (μ : Probe.Law X) (w : ∀ i, Fin (n i) → X → A)

def wordCharge {r : ℕ} (u : Fin r → X → A) (s : Fin r → Bool) :=
  ∫ q, cash (localZ p μ u q) ∂Measure.pi (fun k => (v (s k) : Measure (SimplexRow A)))

include hp hv in
theorem packet_sum_charges
    (hP : ∀ q : Fin h → SimplexRow A,
      P.scalar p q = ∏ i, localZ p μ (w i) (fun j => q (a ⟨i,j⟩))) :
    P.weakCost p c v =
      ∑ i, wordCharge p v μ (w i) (fun j => c (a ⟨i,j⟩)) := by
  let ν := fun j : Fin h => (v (c j) : Measure (SimplexRow A))
  let ρ := blockLaw a ν
  let Z := fun i => localZ p μ (w i)
  change (∫ q, cash (P.scalar p q) ∂Measure.pi ν) = _
  rw [flatten_integral (f:=fun q => cash (P.scalar p q)) a ν (Real.continuous_mul_log.comp (P.scalar_continuous p)).measurable]
  simp only [hP,flatten_apply]
  have hn (i : I) : (∫ q, Z i q ∂ρ i) = 1 :=
    localZ_one p μ (w i) v hv hp (fun j => c (a ⟨i,j⟩))
  have hc (i : I) : Continuous (Z i) := localZ_continuous _ _ _
  exact owner_cash_sum ρ Z
    (fun i => (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun i => (Real.continuous_mul_log.comp (hc i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hn

end Response.SATModel.ReverseReport
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open ReverseReport
set_option maxHeartbeats 800000

variable {Y : Type} [Fintype Y] (s : Frame Y) (v : ReportLaw s.colours)

def ownerPrice (o : s.Site) := wordCharge (newSample s).garden.p v
  (Probe.uniform s.Fresh) (s.letter o) (fun _ => !s.side o)

theorem macro_charge (h : ReportLaw.Bary (newSample s).garden.p v)
    (a : (newSample s).garden.extra.Part) :
    (addPacket (newSample s).garden.extra a).weakCost (newSample s).garden.p
      (fun i => !(newSample s).garden.extra.schedule i) v = ∑ o, s.ownerPrice v o := by
  refine (packet_sum_charges _ _ (newSample s).garden.hp v h _ s.n s.flat
    (Probe.uniform s.Fresh) s.letter (s.block_scalar a)).trans ?_
  apply sum_congr rfl
  intro o _
  unfold ownerPrice
  congr 1
  funext k
  change (!( (layout _).symm (layout _ (s.addr ⟨o,k⟩))).2) = _
  rw [Equiv.symm_apply_apply,addr_side]

#print axioms macro_charge
end Response.SATModel.EnergyBridge.WindowTrace.Frame

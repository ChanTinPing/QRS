module

public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalTapeLaw
public import CriticalQueryTrueResidualForestNativeCorePlantedLabelledReadout
public import CriticalQueryActualLateNativeMixtureKernels
@[expose] public section

/-! Deterministic and uniformly relabelled finite canvases for the core
packet/count readout. The abstract PGW comparison is not silently used
as a comparison of undecorated or unlabelled supports. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

def forestPlantedCoreCanvas (r W n : ℕ) (R : Finset (ℕ×ℕ)) (s : ℕ)
    (w : Path (Option (Fin (W+3))) n) : NativeQueryCanvas r :=
  let D := forestPlantedOrdinalFromTape s W n w
  if h : D.known≤r then nativeCanvasLift h (forestPlantedDecoratedOrdinalPairs R D) else none

def forestPlantedCoreCanvasPerm {r : ℕ} (p : NativeQueryCanvas r) (σ : Equiv.Perm (Fin r)) :
    NativeQueryCanvas r :=
  p.map (fun z=>(z.1,z.2.image (Prod.map σ σ)))

def forestPlantedCoreCanvasRelabel {r : ℕ} (p : NativeQueryCanvas r) :
    FiniteLaw (NativeQueryCanvas r) :=
  mapLaw (uniformFinite (Equiv.Perm (Fin r))) (forestPlantedCoreCanvasPerm p)

omit [DecidableEq Ω] in
theorem forest_planted_core_canvas_projection_tv (r W n : ℕ)
    (R : Ω→Finset (ℕ×ℕ)) (s : Ω→ℕ)
    (P : FiniteLaw Ω) (Q Z : Ω→FiniteLaw (Path (Option (Fin (W+3))) n)) (ε : ℝ)
    (h : EventTVBound (referenceJointMass P Q) (referenceJointMass P Z) ε) :
    let A := fun z : Ω×Path (Option (Fin (W+3))) n=>forestPlantedCoreCanvas r W n (R z.1) (s z.1) z.2
    let B := fun z=>forestPlantedCoreCanvasRelabel (A z)
    EventTVBound (applyFiniteRandomKernel (join P Q) B).mass
      (applyFiniteRandomKernel (join P Z) B).mass ε := by
  intro A B
  change EventTVBound (join P Q).mass (join P Z).mass ε at h
  have hs := mass_l1_common_random_kernel_contracts (join P Q) (join P Z) B
  intro F
  exact (eventTV_of_halfMassL1 _ _ F).trans (hs.trans (halfMassL1_le_of_EventTV _ _ ε h))

def forestPlantedPacketRootPairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Ω→Finset V) (d : V) (ω : Ω) : Finset (ℕ×ℕ) :=
  forestPlantedSeedOrdinalPairs (K ω).toList d (literalInducedPairs G (K ω))

theorem forest_planted_packet_count_to_labelled_canvas
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (W n r : ℕ) (d : V) (μ : ℝ) (hμ : 0≤μ)
    (L C A e : ℝ) (hL : 0<L) (hC : 0≤C) (hA : 0≤A) (he : 0<e)
    (hGood : ∀ ω X, X∈((univ:Finset V)\K ω).powersetCard (k ω) →
      ((forestPlantedReachSet G (K ω∪X) (K ω)).card:ℝ)≤L →
      let T := forestPlantedCursor (K ω) (k ω) (hk ω)
      forestPlantedGoodEager G T (K ω∪X) (forestPlantedTrueCountCost G T W μ hμ) f C A n []) :
    let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
    let Q := fun ω=>mapLaw (pathLaw (actualJointView (trueComponentKernel G (T ω))
      (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W)) [] n) (mapPath Prod.fst n)
    let Z := fun ω=>pathLaw (forestPlantedVisibleKernel (active (T ω).state.queue).length W μ hμ) [] n
    let B := fun z : Ω×Path (Option (Fin (W+3))) n =>
      forestPlantedCoreCanvasRelabel
        (forestPlantedCoreCanvas r W n (forestPlantedPacketRootPairs G K d z.1) (K z.1).card z.2)
    EventTVBound (applyFiniteRandomKernel (join P Q) B).mass
      (applyFiniteRandomKernel (join P Z) B).mass
      ((4*R*(Fintype.card V:ℝ)/(1-nu))/L+
        ((n:ℝ)*C+A*(4*R*(∑ x : V,f x)/(1-nu)))/e+√e) := by
  exact forest_planted_core_canvas_projection_tv r W n (forestPlantedPacketRootPairs G K d)
    (fun ω=>(K ω).card) P _ _ _
    (forest_planted_packet_count_tape_tv P G K k hk q lam nu R hq hRates hRoot hlam hν hν₁ hR
      φ f hφ hev hf W n μ hμ L C A e hL hC hA he hGood)

#print axioms forest_planted_packet_count_to_labelled_canvas
end
end JSP960.CriticalQuery.FixedSample

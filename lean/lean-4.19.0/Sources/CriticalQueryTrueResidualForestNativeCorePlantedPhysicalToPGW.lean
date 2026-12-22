module

public import CriticalQueryTrueResidualForestNativeCorePlantedActualPacketLaw
@[expose] public section

/-! Finite true labelled decorated-core comparison against the planted PGW
count reference, including actual finish and no-extra-edge costs. This is
still a planted-packet law: replacing it by the unconditioned census (and
the forest remainder) is a separate assertion. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

set_option maxHeartbeats 2400000 in
theorem forest_planted_physical_labelled_to_pgw
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (K : Ω→Finset V) (k : Ω→ℕ) (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (Δ B W n r : ℕ) (hn : 0<n) (d : V)
    (hr : ∀ ω,(K ω).card+k ω=r)
    (hΔ : ∀ x,(neighbors G x).card≤Δ) (hCap : Δ≤W+2)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (N : ℝ) (hN : 0<N)
    (hPop : ∀ ω,N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K ω).card:ℝ))
    (μ : ℝ) (hμ : 0≤μ) (C A e : ℝ) (hC : 0≤C) (hA : 0≤A) (he : 0<e)
    (hGood : ∀ ω X, X∈((univ:Finset V)\K ω).powersetCard (k ω) →
      (forestPlantedReachSet G (K ω∪X) (K ω)).card≤n →
      let T := forestPlantedCursor (K ω) (k ω) (hk ω)
      forestPlantedGoodEager G T (K ω∪X) (forestPlantedTrueCountCost G T W μ hμ) f C A n []) :
    let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
    let Z := fun ω=>pathLaw (forestPlantedVisibleKernel (active (T ω).state.queue).length W μ hμ) [] n
    let B₀ := fun z : Ω×Path (Option (Fin (W+3))) n =>
      forestPlantedCoreCanvasRelabel
        (forestPlantedCoreCanvas r W n (forestPlantedPacketRootPairs G K d z.1) (K z.1).card z.2)
    let physical := fun ω=>applyFiniteRandomKernel (retainedSliceLaw (univ\K ω) (k ω) (hk ω))
      (fun X=>forestPlantedPhysicalCanvasKernel G (K ω) X (k ω) n r (hk ω) d)
    let u := (4*R*(Fintype.card V:ℝ)/(1-nu))/(n:ℝ)
    EventTVBound (applyFiniteRandomKernel P physical).mass (applyFiniteRandomKernel (join P Z) B₀).mass
      (2*u+((n:ℝ)*C+A*(4*R*(∑ x : V,f x)/(1-nu)))/e+√e+
        (n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N))) := by
  classical
  intro T Z B₀ physical u
  let Q := fun ω=>mapLaw (pathLaw
    (actualJointView (trueComponentKernel G (T ω))
      (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount W)) [] n) (mapPath Prod.fst n)
  let Ph := applyFiniteRandomKernel P physical
  let De := applyFiniteRandomKernel (join P Q) B₀
  let Id := applyFiniteRandomKernel (join P Z) B₀
  let c := (n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N))
  let z := ((n:ℝ)*C+A*(4*R*(∑ x : V,f x)/(1-nu)))/e+√e
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hp := forest_planted_actual_packet_labelled_comparison P G hTF K k hk Δ B W n r d hr
    hΔ hCap hB N hN hPop
  have hTail := forest_planted_averaged_reach_size_tail P G K k hk q lam nu R hq hRates hRoot
    hlam hν hν₁ hR φ hφ hev n hn0
  let A₀ := fun ω=>sliceMean (univ\K ω) (k ω) (fun X=>
    if n<(forestPlantedReachSet G (K ω∪X) (K ω)).card then (1:ℝ) else 0)
  have hTail' : pathMean P A₀≤u := by
    apply le_trans _ hTail
    unfold pathMean
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro X _
    by_cases he : n<(forestPlantedReachSet G (K ω∪X) (K ω)).card
    · have ht : (n:ℝ)<((forestPlantedReachSet G (K ω∪X) (K ω)).card:ℝ) := by exact_mod_cast he
      simp only [ite_eq_left he,ite_eq_left ht,le_rfl]
    · have ht : ¬(n:ℝ)<((forestPlantedReachSet G (K ω∪X) (K ω)).card:ℝ) := by exact_mod_cast he
      simp only [ite_eq_right he,ite_eq_right ht,le_rfl]
  have hP : halfMassL1 De Ph≤u+c := by
    change halfMassL1 De Ph≤pathMean P A₀+c at hp
    exact hp.trans (add_le_add_left hTail' _)
  have hRef := forest_planted_packet_count_to_labelled_canvas P G K k hk q lam nu R hq hRates
    hRoot hlam hν hν₁ hR φ f hφ hev hf W n r d μ hμ n C A e hn0 hC hA he
    (fun ω X hX hL=>hGood ω X hX (by exact_mod_cast hL))
  have hZ : halfMassL1 De Id≤u+z := by
    have h := halfMassL1_le_of_EventTV De Id _ hRef
    exact h.trans_eq (by dsimp only [z,u]; ring)
  have hSym : halfMassL1 Ph De=halfMassL1 De Ph := by
    unfold halfMassL1
    congr 1
    exact sum_congr rfl (fun a _=>abs_sub_comm (Ph.mass a) (De.mass a))
  intro E
  apply (eventTV_of_halfMassL1 Ph Id E).trans
  apply (halfMassL1_triangle Ph De Id).trans
  rw [hSym]
  exact (add_le_add hP hZ).trans_eq (by dsimp only [z,c]; ring)

#print axioms forest_planted_physical_labelled_to_pgw
end
end JSP960.CriticalQuery.FixedSample

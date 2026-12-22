module

public import CriticalQueryActualLateNativeCyclicPGWLocalCost
public import CriticalQueryTrueResidualForestNativeCorePlantedPhysicalToPGW
public import CriticalQueryActualLateNativeCyclicLambdaBound0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

def nativeCyclicPhysicalCanvas
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Ω→Finset V) (r T : ℕ) (hr : r≤Fintype.card V) (d : V) :
    FiniteLaw (NativeQueryCanvas r) :=
  let k := fun ω=>r-(K ω).card
  let hk : ∀ ω,k ω≤((univ:Finset V)\K ω).card := fun ω=>by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_right hr _
  applyFiniteRandomKernel P (fun ω=>applyFiniteRandomKernel (retainedSliceLaw (univ\K ω) (k ω) (hk ω))
    (fun X=>forestPlantedPhysicalCanvasKernel G (K ω) X (k ω) T r (hk ω) d))

def nativeCyclicIdealPgwCanvas
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Ω→Finset V) (r W T : ℕ) (d : V) (μ : ℝ) (hμ : 0≤μ) :
    FiniteLaw (NativeQueryCanvas r) :=
  let Y := fun ω=>pathLaw (forestPlantedVisibleKernel (K ω).card W μ hμ) [] T
  applyFiniteRandomKernel (join P Y)
    (fun z=>forestPlantedCoreCanvasRelabel
      (forestPlantedCoreCanvas r W T (forestPlantedPacketRootPairs G K d z.1) (K z.1).card z.2))

set_option maxHeartbeats 7000000 in
theorem native_cyclic_physical_canvas_to_ideal_pgw
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (K : Ω→Finset V) (r B W T : ℕ) (hr : r≤Fintype.card V) (hT : 0<T) (d : V)
    (R D J μ lam rb e : ℝ) (hR : 0<R) (hD : 0<D) (hDU:D≤2*R)
    (hμ : 1/64≤μ) (hμ0 : 0≤μ) (hlam : 0<lam) (hrb : 0≤rb) (he : 0<e)
    (φ : V→ℝ) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hν : (r:ℝ)/(Fintype.card V)*lam<1)
    (hK : ∀ ω,(K ω).card≤r ∧ (K ω).card≤T)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤rb)
    (hDeg : ∀ x,R/8≤degreeReal G x∧degreeReal G x≤2*R)
    (hCode : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hWin : ⌈2*R⌉₊≤W+2)
    (hNum : ∀ω,
      let H := (((univ:Finset V)\K ω).card:ℝ)
      let k := ((r-(K ω).card:ℕ):ℝ)
      let q₀ := k/H
      let N := R^2/4
      let b := ((K ω).card:ℝ)+(T:ℝ)*(B:ℝ)
      let qmin := 1/(3*R)
      k<N ∧ N+(2*R)+(T:ℝ)*(2*R)≤H ∧ qmin*H≤k-(T:ℝ) ∧
      b≤R/16 ∧ 1/64≤(R/8-b)*qmin ∧ q₀≤4/R ∧ |q₀*D-μ|≤J)
    (hPop : ∀ ω,R^2/4+(T:ℝ)*⌈2*R⌉₊≤(((univ:Finset V)\K ω).card:ℝ)) :
    let ν := (r:ℝ)/(Fintype.card V)*lam
    let C := nativeCyclicPlantedPgwBase R T (B:ℝ) J
    let f := fun x=>(degreeReal G x/D-1)^2
    let u := (4*rb*(Fintype.card V:ℝ)/(1-ν))/(T:ℝ)
    EventTVBound (nativeCyclicPhysicalCanvas P G K r T hr d).mass
      (nativeCyclicIdealPgwCanvas P G K r W T d μ hμ0).mass
      (2*u+((T:ℝ)*C+8192*(4*rb*(∑ x,f x)/(1-ν)))/e+√e+
        (T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/(R^2/4)))) := by
  intro ν C f u
  let k := fun ω=>r-(K ω).card
  have hk (ω : Ω) : k ω≤((univ:Finset V)\K ω).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_right hr _
  have hRates (ω : Ω) : (k ω:ℝ)/(((univ:Finset V)\K ω).card:ℝ)≤(r:ℝ)/Fintype.card V :=
    native_cyclic_planted_site_rate r hr (K ω)
  have hrt (ω : Ω) : (K ω).card+k ω=r := Nat.add_sub_of_le (hK ω).1
  have hδ (x : V) : (neighbors G x).card≤⌈2*R⌉₊ :=
    Nat.cast_le.mp ((hDeg x).2.trans (Nat.le_ceil _))
  have hCode' (x y : V) : codegreeOff G x y≤(B:ℝ) := by
    by_cases h : x=y
    · rw [codegreeOff,ite_eq_left h]; positivity
    · rw [codegreeOff,ite_eq_right h]; exact Nat.cast_le.mpr (hCode x y h)
  have hGood (ω : Ω) (X : Finset V) (hX : X∈((univ:Finset V)\K ω).powersetCard (k ω))
      (hReach : (forestPlantedReachSet G (K ω∪X) (K ω)).card≤T) :
      let F := forestPlantedCursor (K ω) (k ω) (hk ω)
      forestPlantedGoodEager G F (K ω∪X) (forestPlantedTrueCountCost G F W μ hμ0)
        f C 8192 T [] :=
    native_cyclic_planted_row_cost_0795 G (K ω) X (k ω) T W (hk ω) hX
      R D B J μ hR hD hDU (by positivity) hμ hμ0 hDeg (fun x=>(hδ x).trans hWin)
      hCode' hReach (hK ω).2 (hNum ω)
  have h := forest_planted_physical_labelled_to_pgw P G hTF K k hk
    ((r:ℝ)/Fintype.card V) lam ν rb (by positivity) hRates hRoot hlam rfl hν hrb
    φ f hφ hev (fun _=>sq_nonneg _) ⌈2*R⌉₊ B W T r hT d hrt hδ hWin hCode
    (R^2/4) (by positivity) hPop μ hμ0 C 8192 e
    (native_cyclic_planted_pgw_base_nonneg hR) (by norm_num) he hGood
  dsimp only at h
  have hInit (ω : Ω) : (active (forestPlantedCursor (K ω) (k ω) (hk ω)).state.queue).length=(K ω).card := by
    simp [forestPlantedCursor,forestPlantedFIFOState,active]
  simp only [hInit] at h
  exact h

#print axioms native_cyclic_physical_canvas_to_ideal_pgw
end
end JSP960.CriticalQuery.FixedSample


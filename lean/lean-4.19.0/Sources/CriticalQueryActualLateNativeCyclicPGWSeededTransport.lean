module

public import CriticalQueryActualLateNativeCyclicPGWSeededPin
public import CriticalQueryActualLateNativeCyclicPGWSeedPairMatch
public import CriticalQuerySeededReferenceCanvasOrder
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

def nativePgwClosedCanvasLaw (r W H : ℕ) (seed : Finset (ℕ×ℕ))
    (s : ℕ) (μ : ℝ) (hμ : 0≤μ) : FiniteLaw (NativeQueryCanvas r) :=
  applyFiniteRandomKernel (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H)
    (seededReferenceCanonicalCanvas r W H seed s)

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 7200000 in
/-- Compare two exploration schedules of the same forced seed graph.
The common seeded ER graph is exact, including failure at the common
horizon. All errors are the two finite count/extra-edge comparisons. -/
theorem native_pgw_two_seed_orders_tv {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : List V) (du : V) (ls : List ℕ)
    (hu : u.Nodup) (hv : v.Nodup) (hSupp : u.toFinset=v.toFinset) (hFit : u.length≤r)
    (hLen : v.length=ls.sum)
    (hAdj' : ∀ i j : ℕ,∀ hi : i<v.length,∀ hj : j<v.length,
      G.Adj v[i] v[j]↔(i,j)∈nativeCyclicCanonicalSeedPairs 0 ls)
    (W H : ℕ) (hr : 0<r) (hH : 0<H) (hR : 2*H≤r) (hW : r≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hSub : (r:ℝ)*q<1) :
    let μ := (r:ℝ)*q
    let E := literalInducedPairs G u.toFinset
    let R := forestPlantedSeedOrdinalPairs u du E
    let K := nativeCyclicCanonicalSeedPairs 0 ls
    EventTVBound (nativePgwClosedCanvasLaw r W H R u.length μ (by positivity)).mass
      (nativePgwClosedCanvasLaw r W H K ls.sum μ (by positivity)).mass
      (2*(seededReferenceProductionDebt r u.length H W H q μ+(H:ℝ)^2*q)) := by
  intro μ E R K
  let dr : Fin r := ⟨0,hr⟩
  obtain ⟨rs,rt,hNS,hNT,hS,hT,hST,hRs,hRt,hEq,hWF⟩ :=
    native_cyclic_seed_pair_rank_match dr G u v du ls hu hv hSupp hFit hLen hAdj'
  let F := forestPlantedMapPairs rs dr R
  have hSupport (p : Fin r×Fin r) (hp : p∈F) : p.1∈rs.toFinset∧p.2∈rs.toFinset :=
    forest_planted_map_pairs_support rs dr R hRs p hp
  obtain ⟨Z,A,hZ,hA,hPin⟩ := native_seeded_pair_pins F rs.toFinset hWF hSupport q hq h1
  have hZT (e : Finset (Fin r)) (he : e∈Z) : e.card=2∧e⊆rt.toFinset := by rw [←hST];exact hZ e he
  have hPt (x : Finset (Fin r)→Bool) (hx : seededPinClause A x) :
      forestPlantedMapPairs rt dr K=seededOrderedOf (Z.filter (fun e=>x e=true)) :=
    hEq.symm.trans (hPin x hx).symm
  have hPs (x : Finset (Fin r)→Bool) (hx : seededPinClause A x) :
      forestPlantedMapPairs rs dr R=seededOrderedOf (Z.filter (fun e=>x e=true)) := (hPin x hx).symm
  have h₁ := seeded_reference_conditioned_labelled_canvas_tv rs hNS H W H hr hR hW hH le_rfl q hq h1 hSub
    dr Z R hZ hRs A hA hPs
  have h₂ := seeded_reference_conditioned_labelled_canvas_tv rt hNT H W H hr hR hW hH le_rfl q hq h1 hSub
    dr Z K hZT hRt A hA hPt
  dsimp only at h₁ h₂
  let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
  let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
  let C := applyFiniteRandomKernel Q (seededReferencePhysicalCanvas rs H W H)
  let C' := applyFiniteRandomKernel Q (seededReferencePhysicalCanvas rt H W H)
  have hC : C=C' := by
    unfold C C'
    congr 1
    funext x
    exact seeded_reference_physical_canvas_root_order rs rt hNS hNT hST H W H hW le_rfl x dr
  change EventTVBound C.mass (nativePgwClosedCanvasLaw r W H R rs.length μ (by positivity)).mass _ at h₁
  change EventTVBound C'.mass (nativePgwClosedCanvasLaw r W H K rt.length μ (by positivity)).mass _ at h₂
  rw [←hC,hT] at h₂
  rw [hS] at h₁
  have hLengths : ls.sum=u.length := by
    have hU := List.toFinset_card_of_nodup hu
    rw [hSupp,List.toFinset_card_of_nodup hv,hLen] at hU
    exact hU
  rw [hLengths]
  intro B
  have h := eventTVBound_triangle (fun X=>by simpa only [abs_sub_comm] using h₁ X) h₂ B
  rw [hLengths] at h
  refine h.trans_eq ?_
  dsimp [μ]
  ring

#print axioms native_pgw_two_seed_orders_tv
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateNativeCyclicPGWSeededTransport
public import CriticalQueryActualLateNativeReferenceForestAtomPGWStop
public import CriticalQueryActualLateNativeReferenceForestAtomPGWOverflow
public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

theorem native_prob_kernel_map_out {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (P : FiniteLaw A) (K : A→FiniteLaw B) (f : B→C) :
    mapLaw (applyFiniteRandomKernel P K) f=applyFiniteRandomKernel P (fun x=>mapLaw (K x) f) := by
  apply eqLaw_of_mass
  funext y
  rw [native_pgw_kernel_atom_mass,forest_planted_map_mass_event]
  unfold applyFiniteRandomKernel
  rw [native_eventProb_mapLaw_pullback,native_eventProb_join_exact]
  unfold pathMean
  apply sum_congr rfl
  intro a _
  rw [forest_planted_map_mass_event]
  rfl

private theorem native_seeded_canvas_untrimmed_tv (r W H s : ℕ) (hH : 0<H) (hr : H≤r)
    (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) (E : Finset (ℕ×ℕ)) :
    let P := pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H
    EventTVBound
      (applyFiniteRandomKernel P (fun w=>forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H E s w))).mass
      (nativePgwClosedCanvasLaw r W H E s μ hμ).mass
      ((s:ℝ)/((1-μ)*(H:ℝ))+(H:ℝ)*(μ/((W:ℝ)+2))) := by
  intro P
  let O := nativePGWTapeOverflow W H
  let U := fun tr=>0<forestPlantedVisibleWidth s W (finalHistory H [] tr)
  let bad := fun tr=>U tr∨O tr
  have hA := forest_same_source_random_kernel_agree_except P
    (fun w=>forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H E s w))
    (seededReferenceCanonicalCanvas r W H E s) bad (fun w hp hn=>by
    have hF : forestPlantedVisibleWidth s W (finalHistory H [] w)=0 := Nat.eq_zero_of_not_pos
      (fun h=>hn (Or.inl h))
    have hO : ¬nativePGWTapeOverflow W H w := fun h=>hn (Or.inr h)
    have hG := native_pgw_forest_legal_of_closed r s W H hr μ hμ w hp hO hF
    unfold seededReferenceCanonicalCanvas
    rw [if_pos hG])
  have hU := native_pgw_unfinished_tail s W H μ hμ hμ1 hH
  have hO := native_pgw_overflow_tail s W H μ hμ []
  have hB : eventProb P bad≤eventProb P U+eventProb P O := by
    unfold eventProb
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h1 : U x <;> by_cases h2 : O x <;> simp [bad,h1,h2,P.nonneg x]
  intro B
  exact (eventTV_of_halfMassL1 _ _ B).trans (hA.trans (hB.trans (add_le_add hU hO)))

set_option maxHeartbeats 6800000 in
theorem native_clean_physical_pgw_to_canonical_row
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r L W H : ℕ) (hr : 0<r) (hH : 0<H) (hR : 2*H≤r) (hW : r≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hSub : (r:ℝ)*q<1)
    (d : V) (σ : ℝ) (w : ForestCorePacket V)
    (h : NativeCyclicCleanPacket G (nativePGWCatalog L) σ w)
    (hrS : (nativePacketSeed w).card<r) (htS : (nativePacketSeed w).card≤H) :
    let μ := (r:ℝ)*q
    let s := (nativePacketSeed w).card
    let u := nativePhysicalCyclicProfile r L w
    let S := nativePacketSeed w
    let E := forestPlantedSeedOrdinalPairs S.toList d (literalInducedPairs G S)
    let P := pathLaw (forestPlantedVisibleKernel s W μ (by positivity)) [] H
    EventTVBound
      (applyFiniteRandomKernel P (fun tr=>mapLaw
        (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H E s tr))
        nativeCyclicCanvasOptionKey)).mass
      (nativeCyclicCanonicalPgwKernel r W H L μ (by positivity) u).mass
      (3*(seededReferenceProductionDebt r s H W H q μ+(H:ℝ)^2*q)) := by
  intro μ s u S E P
  obtain ⟨hLeg,v,hv,hVS,hLen,hChart⟩ := native_cyclic_clean_seed_chart G r L H σ w h hrS htS
  let ls := nativeCyclicCanonicalSeedList u
  let K := nativeCyclicCanonicalSeedPairs 0 ls
  have hSL : S.toList.length=s := Finset.length_toList _
  have hLabel : S.toList.toFinset=v.toFinset := by rw [Finset.toList_toFinset,hVS]
  have hβ := native_pgw_two_seed_orders_tv G S.toList v d ls S.nodup_toList hv hLabel
    (by rw [hSL]; exact hrS.le) hLen hChart W H hr hH hR hW q hq h1 hSub
  rw [Finset.toList_toFinset,hSL] at hβ
  have ht := native_seeded_canvas_untrimmed_tv r W H s hH (by omega) μ (by positivity) hSub E
  have hβ' := eventTVBound_pushMass hβ nativeCyclicCanvasOptionKey
  have ht' := eventTVBound_pushMass ht nativeCyclicCanvasOptionKey
  change EventTVBound
    (mapLaw (applyFiniteRandomKernel P (fun w=>forestPlantedCoreCanvasRelabel
      (forestPlantedCoreCanvas r W H E s w))) nativeCyclicCanvasOptionKey).mass
    (mapLaw (nativePgwClosedCanvasLaw r W H E s μ (by positivity)) nativeCyclicCanvasOptionKey).mass _ at ht'
  rw [native_prob_kernel_map_out] at ht'
  have hEq : mapLaw (nativePgwClosedCanvasLaw r W H K ls.sum μ (by positivity))
      nativeCyclicCanvasOptionKey=nativeCyclicCanonicalPgwKernel r W H L μ (by positivity) u := by
    unfold nativePgwClosedCanvasLaw
    rw [native_prob_kernel_map_out]
    unfold nativeCyclicCanonicalPgwKernel
    dsimp only
    rw [if_pos hLeg]
    congr 1
    funext tr
    unfold seededReferenceCanonicalCanvas
    by_cases hGood : nativeCyclicCanonicalForestLegal r W H ls.sum tr
    · change mapLaw (if nativeCyclicCanonicalForestLegal r W H ls.sum tr
          then forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H K ls.sum tr) else dummy none)
         nativeCyclicCanvasOptionKey=_
      rw [if_pos hGood,if_pos hGood]
    · change mapLaw (if nativeCyclicCanonicalForestLegal r W H ls.sum tr
          then forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H K ls.sum tr) else dummy none)
         nativeCyclicCanvasOptionKey=_
      rw [if_neg hGood,if_neg hGood,map_law_dummy_exact]
      rfl
  change EventTVBound
    (mapLaw (nativePgwClosedCanvasLaw r W H E s μ (by positivity)) nativeCyclicCanvasOptionKey).mass
    (mapLaw (nativePgwClosedCanvasLaw r W H K ls.sum μ (by positivity)) nativeCyclicCanvasOptionKey).mass _ at hβ'
  rw [hEq] at hβ'
  intro B
  have h := eventTVBound_triangle ht' hβ' B
  refine h.trans ?_
  unfold seededReferenceProductionDebt
  have hN : 0≤√((H:ℝ)*seededReferenceOneDebt r H q μ) := Real.sqrt_nonneg _
  have hQ : 0≤(H:ℝ)^2*q := by positivity
  linarith only [hN,hQ]

#print axioms native_clean_physical_pgw_to_canonical_row
end
end JSP960.CriticalQuery.FixedSample

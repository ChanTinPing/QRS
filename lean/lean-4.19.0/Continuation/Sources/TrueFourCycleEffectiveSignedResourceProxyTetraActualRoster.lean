module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualCell
public import TrueFourCycleEffectiveSignedResourceProxyTetraActualTipChart
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal Topology Classical
noncomputable section

theorem effective_proxy_tetra_cell_zero_of_invalid
    (n : ℕ) (T : Offer) (z : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (hRoots : Function.Injective roots) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hv : ¬(OwnedMarkedCore.tetra z).valid T (host (physicalCompleteGraph n) h) (roots 0).val) :
    nativeTetraCanonicalEffectiveCell n T z roots hRoots t h=0 := by
  unfold nativeTetraCanonicalEffectiveCell
  dsimp only
  split
  · split
    · rename_i hY
      exact False.elim (hv hY.2)
    · rfl
  · rfl

/-- Both packed tetrahedron parts of the per-seed source (4).
The active and neutral ordered root arrays may genuinely differ, as in
the physical role swap and the subsequent neutral-cycle map. -/
theorem effective_proxy_native_tetra_pointwise_roster
    (n r : ℕ) (T : Offer) (roots neutral : Fin 3→{e // e∈faceEdges T})
    (hR : Function.Injective roots) (hN : Function.Injective neutral)
    (h : PrefixTrace (lowerCommonSteps n)) (a b c : Fin n)
    (hT : faceVerts T={a.val,b.val,c.val}) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hTri : ¬degreeGateTripleLarge n r (host (physicalCompleteGraph n) h))
    {D u v : ℝ} (hD : 0<D) (hu : 0≤u) (hv : 0≤v) (hvu : v≤u)
    (ht : effectiveLinkPhysicalTime D u∈Set.Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D v∈Set.Icc (0:ℝ) 1)
    (hPort : ∀ z : Fin n,
      (OwnedMarkedCore.tetra z.val).valid T (host (physicalCompleteGraph n) h) (roots 0).val →
        EffectiveProxyTetraCellBand n T z.val h D) :
    |∑ z : Fin n,nativeTetraCanonicalEffectiveCell n T z.val roots hR
        ![effectiveLinkPhysicalTime D u,effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v] h|
      ≤(r:ℝ)*((1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u) ∧
    |∑ z : Fin n,nativeTetraCanonicalEffectiveCell n T z.val neutral hN
        ![effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v,0] h|
      ≤(r:ℝ)*((512/D^2)*Real.exp (-v)) := by
  let G := host (physicalCompleteGraph n) h
  let L := (univ : Finset (Fin n)).filter (fun z=>(OwnedMarkedCore.tetra z.val).valid T G (roots 0).val)
  have hCard : (L.card:ℝ)≤r := by
    exact_mod_cast (effective_proxy_tetra_native_valid_tips_card hT hab hac hbc hTri
      (first:=(roots 0).val)).le
  have hSum (F : Fin n→ℝ) (B : ℝ) (hB : 0≤B) (hF : ∀ z∈L,|F z|≤B)
      (hZero : ∀ z∉L,F z=0) : |∑ z,F z|≤(r:ℝ)*B := by
    rw [←Finset.sum_subset (Finset.subset_univ L) (fun z _ hz=>hZero z hz)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x∈L,B := Finset.sum_le_sum hF
      _ = (L.card:ℝ)*B := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hB
  constructor
  · refine hSum _ _ (by positivity) (fun z hz=>?_) (fun z hz=>?_)
    · exact (effective_proxy_tetra_actual_cell_phase n T z.val roots hR h hD hu hv hvu ht hs
        (hPort z (Finset.mem_filter.mp hz).2)).1
    · exact effective_proxy_tetra_cell_zero_of_invalid n T z.val roots hR _ h
        (fun hV=>hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV⟩))
  · refine hSum _ _ (by positivity) (fun z hz=>?_) (fun z hz=>?_)
    · exact (effective_proxy_tetra_actual_cell_phase n T z.val neutral hN h hD hu hv hvu ht hs
        (hPort z (Finset.mem_filter.mp hz).2)).2
    · exact effective_proxy_tetra_cell_zero_of_invalid n T z.val neutral hN _ h
        (fun hV=>hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV⟩))

#print axioms effective_proxy_native_tetra_pointwise_roster
end
end JSP960.TrueFourCycle


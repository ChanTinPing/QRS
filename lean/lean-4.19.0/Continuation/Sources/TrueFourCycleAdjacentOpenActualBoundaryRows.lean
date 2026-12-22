module

-- Source only. Both directed boundary pieces kept on the same physical stars.
public import TrueFourCycleAdjacentOpenActualBoundaryInterior
public import TrueFourCycleAdjacentOpenShortBoundaryFreeSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Both boundary pieces on the literal short length roster. The absolute
values here are cheap after moving-arm head summation, and require no
closing rim or deleted earlier labels. -/
theorem eventually_adjacent_open_actual_boundary_rows {a v : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      (∀ z : Fin 3↪Fin n,(tripleNeighbourFinset g z).card≤20) →
      let D := lowerCommonD n
      let U := degreeGateNormHorizon D
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        ∀ (law : CutEdge g→Measure ℝ), (∀ e,IsProbabilityMeasure (law e)) →
        (∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
        (∀ e∈g.toFinset,e.1<e.2) →
        ∀ (u : GraphVertex g) (z : effectivePhysicalSpoke g u),
          (∑ y : effectivePhysicalSpoke g u,|adjacentOpenCommonBoundaryHead n g u law z y|)≤
            8*U*Real.exp (-U) := by
  filter_upwards [eventually_adjacent_open_static_physical_debts native_c4_cut_a_pos,
    effective_proxy_actual_retained_near_unit ha haη hv hvη (c:=1) zero_le_one,
    eventually_adjacent_open_exact_log_square_cut,eventually_adjacent_open_actual_cut_scale] with
      n hStatic hKappa hCut hScale
  intro r g hStrong hHost hTriple D U os Γ K hK law hProb hLaw hG u z
  let : ∀ e,IsProbabilityMeasure (law e) := hProb
  let I := effectivePhysicalSpoke g u
  let S := adjacentOpenActualShortLengths n
  let P := S.image fun L=>L-1
  let ν (L : ℕ) (x : AdjacentOpenStarWord g u L) := effectiveLabelPathLifetimes x
    (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
  let V (L : ℕ) (x : AdjacentOpenStarWord g u L) :=
    effectiveProxySignedSpokePiece (fun _=>clockMeasure) (ν L x) 1 1
  let F (L : ℕ) (x : AdjacentOpenStarWord g u L) := |V L x 0|+|V L x (Fin.last L)|
  have hD : 0<D := hScale.2.2.1
  have hU : 0≤U := (degree_gate_normal_horizon_pos D hD).le
  have hT : effectiveLinkPhysicalTime D U=1 := degree_gate_normal_time_final D hD
  have ht : effectiveLinkPhysicalTime D U∈Set.Icc (0:ℝ) 1 := by rw [hT]; norm_num
  obtain ⟨κ,hκ,hUp,hGrow⟩ := hKappa r g hStrong K hK
  have hQ (e : CutEdge g) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t := by rw [hLaw e t ht]; exact hUp e t ht
  have hL (L : ℕ) (hLS : L∈S) : 0<L ∧ (L:ℝ)≤(1+Real.log (n:ℝ))^2 := by
    have hMin : 2≤L := (mem_filter.mp hLS).2
    exact ⟨by omega,(hCut.2.2.2 L (Finset.mem_range.mp (mem_filter.mp hLS).1)).2.1⟩
  have hP (p : ℕ) (hp : p∈P) : p+1∈S := by
    obtain ⟨L,hLS,he⟩ := Finset.mem_image.mp hp
    have hPos := (hL L hLS).1
    have H : p+1=L := by omega
    rwa [H]
  have hκL (p : ℕ) (hp : p∈P) : κ^(2*(p+1)+1:ℕ)≤2 :=
    hGrow (p+1) (by simpa only [one_mul] using (hL (p+1) (hP p hp)).2)
  have hRows (p : ℕ) (hp : p∈P) :
      (∑ w : Fin (p+1)→I,∏ j : Fin (p+1),
        effectiveWalkStep (fun _=>effectivePhysicalLink g u D) z w j 0)≤2 :=
    (hStatic g (physicalCompleteOffers n) hHost hD hTriple (p+1) (hL (p+1) (hP p hp)).2 u z).1
  have hBound := adjacent_open_signed_empty_boundaries_free_start g u z law hD hU hκ hQ ht P hκL hRows
  dsimp only at hBound
  rw [hT] at hBound
  have hShift (B : ℕ→ℝ) : (∑ p∈P,B p)=∑ L∈S,B (L-1) := by
    unfold P
    apply sum_image
    intro L hLS M hMS he
    have hL0 := (hL L hLS).1
    have hM0 := (hL M hMS).1
    change L - 1 = M - 1 at he
    omega
  have h1 (y : I) : |adjacentOpenCommonBoundaryHead n g u law z y|≤
      ∑ L∈S,∑ x : AdjacentEndpointFunctions g u L (offEndpoint u.val z.val.val)
        (offEndpoint u.val y.val.val),F L x.val := by
    unfold adjacentOpenCommonBoundaryHead
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L _=>?_ )
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=>?_ )
    exact abs_add_le _ _
  refine (sum_le_sum fun y _=>h1 y).trans ?_
  rw [sum_comm]
  have hArrival (L : ℕ) : (∑ y : I,∑ x : AdjacentEndpointFunctions g u L
      (offEndpoint u.val z.val.val) (offEndpoint u.val y.val.val),F L x.val)=
      ∑ w : Fin L→I,F L (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) := by
    simpa only [ite_true] using adjacent_physical_free_arrival_sum g u hG z (fun _=>True) (F L)
  simp_rw [hArrival]
  refine le_trans (le_of_eq ?_) hBound
  let H (L : ℕ) := ∑ w : Fin L→I,F L (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w)
  change (∑ L∈S,H L)=∑ p∈P,H (p+1)
  rw [hShift (fun p=>H (p+1))]
  apply sum_congr rfl
  intro L hLS
  have hEq : L-1+1=L := Nat.sub_add_cancel (hL L hLS).1
  rw [hEq]

#print axioms eventually_adjacent_open_actual_boundary_rows
end
end JSP960.TrueFourCycle

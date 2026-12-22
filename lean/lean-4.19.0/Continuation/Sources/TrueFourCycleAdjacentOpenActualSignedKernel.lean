module

-- Source only. Actual trimmed jointly-open K versus one common signed K' on missing pairs.
public import TrueFourCycleAdjacentOpenActualBoundaryRows
public import TrueFourCycleAdjacentOpenActualInteriorTail
public import TrueFourCycleAdjacentOpenSamePrivateWedgeMain
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open JSP960.BookSingleSurvival.Actual
open scoped Classical BigOperators Topology
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

private theorem adjacent_open_physical_pullback_add {n : ℕ} (g : Graph)
    (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (M N : (u : GraphVertex g)→Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (w : AdjacentWedgeKey n) :
    adjacentOpenActualSignedStars g hG hN (fun u=>M u+N u) w =
      adjacentOpenActualSignedStars g hG hN M w+adjacentOpenActualSignedStars g hG hN N w := by
  by_cases h : w.a∈adjacentLocalLiveNbr g w.v ∧ w.c∈adjacentLocalLiveNbr g w.v ∧ edge w.a.val w.c.val∉g.toFinset
  · have hv : w.v.val∈graphEndpoints g := adjacent_live_anchor_exists h.1
    simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_left h,dite_eq_left hv,Matrix.add_apply]
  · simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_right h,add_zero]

private theorem adjacent_open_actual_horizon_sqrt {D : ℝ} (hD : 0<D) :
    Real.sqrt D*Real.exp (-degreeGateNormHorizon D)≤1 := by
  have hS : degreeGateNormHorizon D=Real.log (1+2*D)/2 := rfl
  rw [hS,show -(Real.log (1+2*D)/2)=-(Real.log (1+2*D)*(1/2)) by ring,
    Real.exp_neg,←Real.rpow_def_of_pos (by positivity),←Real.sqrt_eq_rpow,
    ←div_eq_mul_inv,div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.sqrt_le_sqrt (by linarith only [hD.le])

set_option maxHeartbeats 11000000 in
/-- Both rigorous inputs for the adjacent local-box contraction: the
literal K→K' loss and the grouped absolute K' mass. K' keeps the two
boundary pieces and the two full signed interiors; both short trim
and long native discard charge the exact original K. -/
theorem eventually_adjacent_open_actual_signed_kernel {a v δ : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000)
    (hδ : 0<δ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ hist : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) hist
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      (∀ j : Fin 3↪Fin n,(tripleNeighbourFinset g j).card≤20) →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let ε := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      (∀ j : Fin n,((adjacentLocalLiveNbr g j).card:ℝ)≤3*Real.sqrt n*Real.sqrt D) →
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)) (K' : AdjacentWedgeKey n→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ w : AdjacentWedgeKey n, ¬(w.a∈adjacentLocalLiveNbr g w.v ∧ w.c∈adjacentLocalLiveNbr g w.v ∧
          edge w.a.val w.c.val∉g.toFinset)→K' w=0) ∧
        (∑ w,|nativeAdjacentEffectiveByKey w hist-K' w|)≤4*(n:ℝ)^(-B)+
          18300*(n:ℝ)^(3/2:ℝ)*Real.sqrt D*(1+Real.log (n:ℝ))^10*(ε+D⁻¹) ∧
        (∑ w,|K' w|)≤1585*(n:ℝ)^((3/2:ℝ)+δ) := by
  filter_upwards [eventually_adjacent_open_native_retained_short_rows ha haη hv hvη,
    eventually_adjacent_open_actual_boundary_rows ha haη hv hvη,
    eventually_adjacent_open_actual_interior_tail ha haη hv hvη (B+2),
    eventually_adjacent_open_same_suffix_wedge_main_bound ha haη hv hvη hδ,
    eventually_adjacent_open_native_anchor_error_splice B,
    eventually_adjacent_open_exact_log_square_cut,
    effective_proxy_fixed_polylog_below_small_power 24 1 hδ (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hShort hBnd hInterior hMain hSplice hCut hLog hn
  intro r hist g hg hGood hHost hTriple D os Γ ε hDeg
  obtain ⟨K,law,hK,hPr,hProb,hLawC,hLaw,hShortG⟩ := hShort r hist hg hGood hHost hTriple
  let : ∀ e,IsProbabilityMeasure (law e) := hProb
  obtain ⟨_,_,hGeom⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hG : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>(hGeom e (List.mem_toFinset.mp he)).1
  have hN : ∀ e∈g.toFinset,e.2<n := fun e he=>(hGeom e (List.mem_toFinset.mp he)).2
  let N := (n:ℝ)
  let U := degreeGateNormHorizon D
  let J := 3*Real.sqrt N*Real.sqrt D
  let W := 6100*(1+Real.log N)^10*(ε+D⁻¹)
  let θ := effectiveProxyPrivateClampedRatio Γ K D
  let A (u : GraphVertex g) := adjacentOpenCommonBoundaryHead n g u law
  let C (u : GraphVertex g) := adjacentOpenSamePrivateMain g u D θ
  let P (u : GraphVertex g) := adjacentOpenSamePrivateFiniteMain n g u D θ
  let H (u : GraphVertex g) := adjacentOpenCommonRetainedHead n g u law
  let K' : AdjacentWedgeKey n→ℝ := adjacentOpenActualSignedStars g hG hN (fun u=>A u+C u)
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD1 hD2
  have hD : 0<D := zero_lt_one.trans_le hD1
  have hN₃ : 3≤N := by unfold N; exact_mod_cast (show 3≤n by omega)
  have hN₀ : 0<N := by linarith only [hN₃]
  have hU : 0≤U := (degree_gate_normal_horizon_pos D hD).le
  have hUL : U≤Real.log N := effective_anchor_horizon_log hN₃ hD hD2
  have hJ : 0≤J := by unfold J; positivity
  have hε : 0≤ε := hCut.2.1
  have hW : 0≤W := by unfold W; positivity
  have hθc (e : CutEdge g) : Continuous (θ e) := by
    unfold θ effectiveProxyPrivateClampedRatio
    let c (t : ℝ) := degreeGateWindowClamp U t
    have hc : Continuous c := by unfold c degreeGateWindowClamp; fun_prop
    have hT : Continuous (effectiveLinkPhysicalTime D) := by unfold effectiveLinkPhysicalTime; fun_prop
    exact (Real.continuous_exp.comp hc).mul
      ((effective_core_survive_continuous Γ (extendMap K) (continuous_extendMap K) e).comp (hT.comp hc))
  have hPhase (z : ℝ) (hz : z∈Set.Icc 0 U) : effectiveLinkPhysicalTime D z∈Set.Icc (0:ℝ) 1 :=
      effective_log_phase_is_physical hD hz
  have hΘ (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc 0 U) :
      offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=Real.exp (-z)*θ e z := by
    rw [hLaw _ _ (hPhase z hz)]
    unfold θ effectiveProxyPrivateClampedRatio
    rw [degree_gate_windowClamp_eq hz,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  refine ⟨K,K',hK,hPr,?_,?_,?_⟩
  · intro w h
    simp only [K',adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_right h]
  · have hErr (u : GraphVertex g) :
        (∑ i : effectivePhysicalSpoke g u,∑ j : effectivePhysicalSpoke g u,
          if adjacentOpenPhysicalMissingPair g u i j then
            |adjacentOpenNativeShortPhysical hist hG hN u i j-(A u+C u) i j| else 0)≤
          (Fintype.card (effectivePhysicalSpoke g u):ℝ)*(W+N^(-(B+2))) := by
      let I := effectivePhysicalSpoke g u
      let keep := adjacentOpenPhysicalMissingPair g u
      let S := adjacentOpenNativeShortPhysical hist hG hN u
      have hPt (i j : I) :
          (if keep i j then |S i j-(A u+C u) i j| else 0)≤
          (if keep i j then |S i j-H u i j| else 0)+(if keep i j then |P u i j-C u i j| else 0) := by
        by_cases hij : keep i j
        · simp only [ite_eq_left hij]
          have hEq : H u i j=(A u+P u) i j :=
            adjacent_open_short_boundary_interior_exact n g u hD
              (le_trans (by decide) hCut.1) hG law hLawC θ hθc hPhase hΘ i j hij
          have hDiff : H u i j-(A u+C u) i j=P u i j-C u i j := by
            rw [hEq]
            simp only [Matrix.add_apply]
            ring
          exact (abs_sub_le (S i j) (H u i j) ((A u+C u) i j)).trans_eq
            (by rw [hDiff])
        · simp only [ite_eq_right hij,zero_add,le_refl]
      have hTurn := sum_le_sum (s:= (univ : Finset I)) (fun i _=>
        sum_le_sum (s:= (univ : Finset I)) (fun j _=>hPt i j))
      simp only [sum_add_distrib] at hTurn
      have hS : (∑ i : I,∑ j : I,if keep i j then |S i j-H u i j| else 0)≤
          (Fintype.card I:ℝ)*W := by
        refine le_trans (b:=∑ _i : I,W) (sum_le_sum fun i _=>hShortG hG hN u i) ?_
        simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]
      have hT := hInterior r g hg K hK hPr u
      have hTail : (∑ i : I,∑ j : I,if keep i j then |P u i j-C u i j| else 0)≤
          (Fintype.card I:ℝ)*N^(-(B+2)) := by
        by_cases hI : Nonempty I
        · have hC : (1:ℝ)≤Fintype.card I := by
            let := hI
            exact_mod_cast Fintype.card_pos
          exact hT.trans ((le_mul_of_one_le_left (Real.rpow_nonneg hN₀.le _) hC))
        · let : IsEmpty I := not_nonempty_iff.mp hI
          simp
      exact hTurn.trans ((add_le_add hS hTail).trans_eq (by ring))
    have hR := hSplice hist hGood hHost hD hG hN (fun u=>A u+C u) J (W+N^(-(B+2)))
      hJ (by positivity) hDeg hErr
    have hJN : J≤3*N := by
      have hSqrt := Real.sqrt_le_sqrt hD2
      unfold J
      exact (mul_le_mul_of_nonneg_left hSqrt (by positivity : 0≤3*Real.sqrt N)).trans_eq (by
        rw [mul_assoc,Real.mul_self_sqrt hN₀.le])
    have hJtail : N*J*N^(-(B+2))≤3*N^(-B) := by
      calc
        _ ≤ (N*(3*N))*N^(-(B+2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJN hN₀.le) (by positivity)
        _ = 3*N^(2:ℝ)*N^(-(B+2)) := by rw [Real.rpow_two]; ring
        _ = _ := by rw [mul_assoc,←Real.rpow_add hN₀,show (2:ℝ)+ -(B+2)= -B by ring]
    have hPay : N*J*W = 18300*N^(3/2:ℝ)*Real.sqrt D*(1+Real.log N)^10*(ε+D⁻¹) := by
      have hN₁ : N*Real.sqrt N=N^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
      unfold J W
      rw [show N*(3*Real.sqrt N*Real.sqrt D)=3*(N*Real.sqrt N)*Real.sqrt D by ring,hN₁]
      ring
    change _≤4*N^(-B)+18300*N^(3/2:ℝ)*Real.sqrt D*(1+Real.log N)^10*(ε+D⁻¹)
    calc
      _ ≤ N^(-B)+N*J*(W+N^(-(B+2))) := hR
      _ = N^(-B)+N*J*W+N*J*N^(-(B+2)) := by ring
      _ ≤ _ := by rw [hPay]; linarith only [hJtail]
  · have hInt := hMain r g hg hHost K hK hPr law hProb hLaw hDeg hG hN
    have hA (u : GraphVertex g) :
        (∑ i,∑ j,|A u i j|)≤(Fintype.card (effectivePhysicalSpoke g u):ℝ)*(8*U*Real.exp (-U)) := by
      refine le_trans (b:=∑ _i : effectivePhysicalSpoke g u,8*U*Real.exp (-U))
        (sum_le_sum fun i _=>hBnd r g hg hHost hTriple K hK law hProb hLaw hG u i) ?_
      simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]
    have hB := adjacent_open_actual_signed_stars_mass g hG hN A hJ
      (by positivity : 0≤8*U*Real.exp (-U)) hDeg hA
    have hBA :
        N*J*(8*U*Real.exp (-U))≤N^((3/2:ℝ)+δ) := by
      have hPay := adjacent_open_actual_horizon_sqrt hD
      have hLog0 : 0≤Real.log N := Real.log_nonneg (by linarith only [hN₃])
      have hU' : 24*U≤N^δ := by
        refine (show 24*U≤24*(1+20*Real.log N)^1 by
          simp only [pow_one]; linarith only [hUL,hLog0]).trans hLog
      have hN₁ : N*Real.sqrt N=N^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
      calc
        _ = (N*Real.sqrt N)*(24*U)*(Real.sqrt D*Real.exp (-U)) := by unfold J; ring
        _ ≤ (N*Real.sqrt N)*(24*U)*1 := mul_le_mul_of_nonneg_left hPay (by positivity)
        _ ≤ _ := by
          rw [mul_one,hN₁,Real.rpow_add hN₀]
          exact mul_le_mul_of_nonneg_left hU' (Real.rpow_nonneg hN₀.le _)
    have hPiece :
        (∑ w,|K' w|)≤
          (∑ w : AdjacentWedgeKey n,|adjacentOpenActualSignedStars g hG hN A w|)+
          (∑ w : AdjacentWedgeKey n,|adjacentOpenActualSignedStars g hG hN C w|) := by
      rw [←sum_add_distrib]
      exact sum_le_sum fun w _=>by
        rw [show K' w=_ from adjacent_open_physical_pullback_add g hG hN A C w]
        exact abs_add_le _ _
    refine hPiece.trans ((add_le_add (hB.trans hBA) hInt).trans_eq ?_)
    ring

#print axioms eventually_adjacent_open_actual_signed_kernel
end
end JSP960.TrueFourCycle

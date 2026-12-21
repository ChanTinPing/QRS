module

-- Source only. Exact same limiting K for both free signed main sectors.
public import TrueFourCycleAdjacentOpenSignedFlowMass
public import TrueFourCycleAdjacentOpenNativeBareLinkRows
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPrivateRatioBand
public import TrueFourCycleEffectiveSignedResourceProxyPathOperatorSameField
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open MeasureTheory Matrix Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Catalog
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Topology Classical
noncomputable section

def adjacentOpenSamePrivateMain (g : Graph) (u : GraphVertex g) (D : ℝ)
    (θ : CutEdge g→ℝ→ℝ) : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  let S := degreeGateNormHorizon D
  let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
    (effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))
  let R := effectiveNativeRimMatrix g u D θ
  let m := fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s
  let Z := effectiveNormalizedSpokeCentre R m
  let E := fun s=>effectiveArmTotal F false s S
  adjacentOpenEndpointWeighted (fun x=>m x S) (fun x=>m x S)
    (effectiveEntryIntegral ((volume : Measure (ℝ×ℝ)).restrict (Set.Icc 0 S ×ˢ Set.Icc 0 S))
      (fun z=>E z.1*Z z*(E z.2)ᵀ)+
    effectiveEntryIntegral ((volume : Measure ℝ).restrict (Set.Icc 0 S))
      (fun s=>E s*(Real.exp s • R s)*(E s)ᵀ))

set_option maxHeartbeats 6500000 in
/-- Per-anchor signed bound on the literal common limiting K used in
the relative trim, for any product life representation of that K.
Only the exact two interior sectors appear here; boundary, overlap,
repeat and chord charges are not hidden in this result. -/
theorem adjacent_open_same_private_main_bound
    {T : Type} [DecidableEq T] {g : Graph}
    (Γ : Catalog (E:=CutEdge g) (T:=T)) (K : C(ClockWindow,(CutEdge g×T)→ℝ))
    {D P : ℝ} (hD : 0<D) (hP : 0≤P)
    (hPriv : EffectiveProxyPrivateData Γ (extendMap K) D)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t)
    (u : GraphVertex g)
    (hBare : ∀ x,∑ y,effectivePhysicalLink g u D x y≤2)
    (hSigned : ∀ α β,0≤α→α≤β→β≤degreeGateNormHorizon D→
      let θ := effectiveProxyPrivateClampedRatio Γ K D
      let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
      effectiveTwoMarginals (effectiveOrderedEvolution false α
        (fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)) β) P) :
    effectiveEntryAbsSum (adjacentOpenSamePrivateMain g u D (effectiveProxyPrivateClampedRatio Γ K D))≤
      528*P^2*(Fintype.card (effectivePhysicalSpoke g u):ℝ)*Real.exp (-degreeGateNormHorizon D) := by
  let I := effectivePhysicalSpoke g u
  let S := degreeGateNormHorizon D
  let A := effectivePhysicalLink g u D
  let θ := effectiveProxyPrivateClampedRatio Γ K D
  let W t := effectiveWeightedLink A (effectivePhysicalArrivalRatio g u θ t)
    (effectivePhysicalRimRatio g u θ t)
  let F t := effectiveMatrixCLM (I:=I) (W t)
  let R := effectiveNativeRimMatrix g u D θ
  let m (j : I) (s : ℝ) := Real.exp (-s)*θ j.val s
  let Z := effectiveNormalizedSpokeCentre R m
  have hθ := effective_proxy_signed_private_ratio_band Γ K hD hPriv
  have hθc (e) : Continuous (θ e) := by
    unfold θ effectiveProxyPrivateClampedRatio
    let c (t : ℝ) := degreeGateWindowClamp S t
    have hc : Continuous c := by unfold c degreeGateWindowClamp; fun_prop
    have hT : Continuous (effectiveLinkPhysicalTime D) := by unfold effectiveLinkPhysicalTime; fun_prop
    exact (Real.continuous_exp.comp hc).mul
      ((effective_core_survive_continuous Γ (extendMap K) (continuous_extendMap K) e).comp (hT.comp hc))
  have hWc : Continuous W := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    change Continuous (fun s=>A x y*θ y.val s*effectivePhysicalRimRatio g u θ s x y)
    exact (continuous_const.mul (hθc y.val)).mul (effective_physical_rim_ratio_continuous g u θ hθc x y)
  have hF : Continuous F := effective_matrix_clm_continuous.comp hWc
  have hR : Continuous R := effective_native_rim_matrix_continuous g u D θ hθc
  have hm (i : I) : Continuous (m i) :=
    (Real.continuous_exp.comp continuous_neg).mul (hθc i.val)
  have hZ : Continuous Z := effective_normalized_spoke_centre_continuous R m hR hm
  have hCap (s : ℝ) (i j : I) : |R s i j|≤2*A i j := by
    have ha : 0≤A i j := effective_physical_link_nonneg g u hD.le i j
    unfold R effectiveNativeRimMatrix
    rw [abs_mul,abs_of_nonneg (effective_physical_link_nonneg g u hD.le i j)]
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold effectivePhysicalRimRatio
    dsimp only
    split
    · rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (hθ _ _).1)]
      exact (hθ _ _).2
    · norm_num
  have hACol (j : I) : ∑ i,A i j≤2 := by
    unfold A
    simp_rw [fun i=>effective_physical_link_symmetric g u D i j]
    exact hBare j
  have hRr (s : ℝ) (i : I) : rowAbs (R s) i≤4 := by
    unfold rowAbs
    refine (sum_le_sum fun j _=>hCap s i j).trans ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hBare i) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  have hRc (s : ℝ) (j : I) : columnAbs (R s) j≤4 := by
    unfold columnAbs
    refine (sum_le_sum fun i _=>hCap s i j).trans ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hACol j) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  have hW (s : ℝ) (i j : I) : |W s i j|≤2*|R s i j| := by
    rw [show W s i j=R s i j*θ j.val s from (effective_native_rim_matrix_as_weight g u D θ s i j).symm,
      abs_mul,abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (hθ _ _).1),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hθ _ _).2 (abs_nonneg _)
  have hNorm (s : ℝ) : ‖F s‖≤8 := by
    apply signed_operator_absolute_row_column _ (by norm_num)
    · intro i
      simp only [F,effective_euclidean_matrix_entry]
      refine (sum_le_sum fun j _=>hW s i j).trans ?_
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (hRr s i) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
    · intro j
      simp only [F,effective_euclidean_matrix_entry]
      refine (sum_le_sum fun i _=>hW s i j).trans ?_
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (hRc s j) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  have hReal (s : ℝ) (hs : s∈Set.Icc 0 S) (x : I) :
      m x s=offLifetimeTail (law x.val) (effectiveLinkPhysicalTime D s) := by
    rw [hLaw x.val (effectiveLinkPhysicalTime D s) (effective_log_phase_is_physical hD hs)]
    unfold m θ effectiveProxyPrivateClampedRatio
    rw [degree_gate_windowClamp_eq hs,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hUnit (s : ℝ) (hs : s∈Set.Icc 0 S) (x : I) : m x s∈Set.Icc (0:ℝ) 1 := by
    rw [hReal s hs x]
    unfold offLifetimeTail
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have hμ : law x.val (Ioi (effectiveLinkPhysicalTime D s))≤1 :=
      (measure_mono (Set.subset_univ _)).trans_eq (by simp)
    exact (ENNReal.toReal_mono (by simp) hμ).trans_eq ENNReal.toReal_one
  have hScale (s : ℝ) (i : I) : |m i s|≤2*Real.exp (-s) := by
    unfold m
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (hθ _ _).1),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hθ _ _).2 (Real.exp_nonneg _)
  have hU : 0≤S := (degree_gate_normal_horizon_pos D hD).le
  have hZr (z : ℝ×ℝ) (hz : z∈Set.Icc 0 S ×ˢ Set.Icc 0 S) (i : I) :
      rowAbs (Z z) i≤32*Real.exp (min z.1 z.2) := by
    have hi : min z.1 z.2∈Set.Icc 0 S := ⟨le_min hz.1.1 hz.2.1,(min_le_left _ _).trans hz.1.2⟩
    have hu : max z.1 z.2∈Set.Icc 0 S := ⟨hz.1.1.trans (le_max_left _ _),max_le hz.1.2 hz.2.2⟩
    have H := effective_normalized_spoke_centre_marginals R m z (A:=4) (B:=2)
      (by norm_num) (by norm_num) hRr hRc (fun x=>(hUnit _ hu x).1)
      (fun x=>(hUnit _ hi x).1) (fun x=>(hUnit _ hi x).2)
      (fun x=>(le_abs_self _).trans (hScale _ x))
    exact (H.1 i).trans_eq (by norm_num)
  exact adjacent_open_free_mass_of_signed_flow F hF (by norm_num) hNorm
    (fun s hs=>hSigned s S hs.1 hs.2 le_rfl) hU hP Z R hZ hR hZr (fun s _=>hRr s)
    (fun j=>m j S) (fun j=>m j S) (hScale S) (hScale S)

set_option maxHeartbeats 5000000 in
theorem eventually_adjacent_open_same_suffix_main_bound {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J : ℕ,∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      let D := lowerCommonD n
      let S := degreeGateNormHorizon D
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        ∀ (law : CutEdge g→Measure ℝ), (∀ e,IsProbabilityMeasure (law e)) →
        (∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
        ∀ (u : GraphVertex g),
        let P := 2*(J:ℝ)*(1+20*Real.log (n:ℝ))^J+2
        effectiveEntryAbsSum (adjacentOpenSamePrivateMain g u D
          (effectiveProxyPrivateClampedRatio Γ K D))≤
          528*P^2*(Fintype.card (effectivePhysicalSpoke g u):ℝ)*Real.exp (-S) := by
  obtain ⟨J,I,hOp⟩ := effective_proxy_actual_suffix_operator_on_private_field ha haε hv hvε
  refine ⟨J,?_⟩
  filter_upwards [hOp,eventually_ge_atTop (12:ℕ)] with n hN hn
  intro r g hg hNative D S os Γ K hK hPriv law hProb hLaw u P
  letI : ∀ e,IsProbabilityMeasure (law e) := hProb
  have hD : 0<D :=
    zero_lt_one.trans_le (native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl).1
  have h₁ : 1≤n := by omega
  have hLog : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast h₁)
  have hP : 0≤P := by unfold P; positivity
  exact adjacent_open_same_private_main_bound Γ K hD hP hPriv law hLaw u
    (adjacent_open_native_endpoint_bare_link_rows h₁ native_c4_cut_a_pos hNative hD u)
    (fun α β ha hab hb=>(hN r g hg K hK u).1 false α β ha hab hb)

#print axioms adjacent_open_same_private_main_bound
#print axioms eventually_adjacent_open_same_suffix_main_bound
end
end JSP960.TrueFourCycle

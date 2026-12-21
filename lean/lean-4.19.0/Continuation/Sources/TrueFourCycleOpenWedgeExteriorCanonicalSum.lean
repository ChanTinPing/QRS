module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExteriorAllSheets
public import TrueFourCycleNativeLateLongExteriorCanonicalSum
public import TrueFourCycleNativeLateLongExteriorAllSheets
public import TrueFourCycleNativeLateLongExteriorFinalScalar
public import TrueFourCycleNativeLateLongExteriorCanonicalHost
public import TrueFourCycleNativeLateTetraExteriorCanonicalSum
public import TrueFourCycleNativeLateLongTwoSparse
@[expose] public section

/-! Sum the actual true-prefix, low-raw ordinary rejected
pivots for every allowable induced long core on one fixed
anchor triple. Counts and guards are on the shared cut. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxRecDepth 5000
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (ValidAnchoredInitialLink N L v a b) := Fintype.ofFinite _

abbrev OpenWedgeOrdinaryActualCfg (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let q := nativeTerminalDepth n
  let H := lowerCommonSteps n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  ∀ h : PrefixTrace H,
    let G := host g h
    let os := seedDisabledCatalog all G T
    Option (OpenWedgeAnchoredPrefixHost Unit (conePathClosure vs :: G) os (2*q) q n (sharedUpperRows n) L v vs
      seed seen (nativeLongConeBan os seed) (lowerCommonD n))

noncomputable def nativeOpenWedgeOrdinaryPrefixMass (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
    (cfg : OpenWedgeOrdinaryActualCfg n T L v vs) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T
  let ban (h : PrefixTrace H) := nativeLongConeBan (os h) seed
  let Q := prefixLaw all H g
  ∑ h∈Q.outcomes,Q.weight h*(∑ u : EffectiveScopedBase (conePathClosure vs :: host g h) (os h)
    (2*nativeTerminalDepth n) (ban h),
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (openWedgeExteriorPrefixMarkerEvent g (nativeC4Strong n) v vs seed seen (conePathClosure vs)
          (fun h=>conePathClosure vs :: host g h) os ban
          (lowerCommonD n) cfg h u)).toReal)

set_option maxHeartbeats 18000000 in
theorem eventually_native_open_wedge_exterior_actual_prefix_sum_scaled :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c A : ℕ),A≤2*nativeTerminalDepth n+1 →
      ∀ (cfg : ∀ k : Fin A,∀ y : ValidAnchoredInitialLink n (k.val+1) v a c,
        OpenWedgeOrdinaryActualCfg n T (k.val+1) v y.val.val),
      let F (k : Fin A) : ℝ :=
        if 2≤k.val+1 then
          (∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
            nativeOpenWedgeOrdinaryPrefixMass n T (k.val+1) v y.val.val (cfg k y))
        else 0
      let p := paddedPrefixDensity (nativeSixWidth n) (lowerCommonSteps n) n (lowerCommonM₀ n)
        ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)
      p*(∑ k : Fin A,F k)≤(n:ℝ)^(-9/4:ℝ) := by
  let a₀ := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a₀)
  have ha : 0<a₀ := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hDlarge : ∀ᶠ n : ℕ in atTop,1024≤lowerCommonD n := by
    have hη := sharedCutEta_lower_admissible
    have hN := (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<2*sharedCutEta by linarith [hη.1])).eventually_ge_atTop 1024))
    filter_upwards [hN,eventually_ge_atTop (12:ℕ)] with n hn h12
    exact hn.trans (integer_cut_polynomial_corridor hη.1.le (by norm_num [sharedCutEta]) h12).2.2.1
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ (show 0<a₀/4 by positivity) hδ,
    hDlarge,eventually_native_six_width,native_terminal_integer_bounds,eventually_native_c4_base_data,
    eventually_ge_atTop (12:ℕ),eventually_anchored_long_actual_exterior_length_sum]
    with n hδn hCorr hDlarge hW hInt hBase hn hBound
  intro T v a c A hA cfg F pm
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T
  let q := nativeTerminalDepth n
  let row := sharedUpperRows n
  let cap := nativeSixWidth n
  let D := lowerCommonD n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hM : 0<lowerCommonM₀ n := by linarith only [hm',Nat.cast_nonneg (α:=ℝ) H]
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hTrack := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm'
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he =>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨hSmall,_,hRel⟩ := hCorr cap hW
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  have hDen : (n:ℝ)*p^2≤2*D := hRel.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (11/10:ℝ)≤2) (by linarith : 0≤lowerCommonD n))
  let R (k : ℕ) := 2*(∑ b∈Finset.range (20*(q+1)+1),∑ s∈Finset.range (q+1),
    actualLongExteriorLengthPrice (n:ℝ) p row D k b s)
  have hAlpha : 0≤paidWindowMass D 1 := (paid_window_small_on_unit hDlarge
    (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hR (k : ℕ) : 0≤R k := by unfold R actualLongExteriorLengthPrice; positivity
  have hEach (k : Fin A) (hL : 2≤k.val+1) (y : ValidAnchoredInitialLink n (k.val+1) v a c) :
      p*nativeOpenWedgeOrdinaryPrefixMass n T (k.val+1) v y.val.val (cfg k y)≤R k.val := by
    let xs := y.val.val
    let L := k.val+1
    let seed := conePathCore v xs
    let seen := conePathVertices v xs
    let ban (h : PrefixTrace H) := nativeLongConeBan (os h) seed
    have hCard : seed.card=2*k.val+4 := by
      rw [conePathCore_card v xs y.property (show 2≤L by omega)]
      omega
    have hInit : seen.card≤2*seed.card := by
      rw [conePathVertices_card v xs y.property,hCard]
      omega
    have hCap : seed.card+1+2*(20*(q+1)+1)≤cap := by
      have hk := k.isLt
      rw [hCard]
      unfold cap nativeSixWidth
      change A≤2*q+1 at hA
      omega
    have hBound := open_wedge_exterior_against_actual_accepted_prefix all g good H cap hN hm' hδn.1 hell hTrack
      hCanon hSmall (2*q) q n row L v xs y.property (by omega) (by omega) hInt.2.2.1 seed
      (by rw [hCard]; omega) seen (preplanted_long_cone_is_two_sparse v xs) hInit
      (conePathClosure xs) (fun h=>conePathClosure xs::host g h) os ban
      (Finset.mem_insert_self _ _) (fun _=>List.toFinset_cons) D hDlarge (cfg k y) hCap
    refine (mul_le_mul_of_nonneg_left hBound hp).trans_eq ?_
    unfold R
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro s _
    dsimp only
    rw [long_exterior_plans_card,hCard]
    have hExp : 2*k.val+4+1+2*(b+1)=7+2*(k.val+b) := by omega
    have hOld : p^(7+2*(k.val+b))=p^(7+2*(k.val+b)-1)*p := by
      conv_lhs => rw [show 7+2*(k.val+b)=(7+2*(k.val+b)-1)+1 by omega,pow_succ]
    rw [hExp]
    simp only [actualLongExteriorLengthPrice,L,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,hOld]
    have hMul (u v w : ℝ) : p*(2*(u*(v*w)))=2*(u*((v*p)*w)) := by ring
    exact hMul _ _ _
  have hAll (k : Fin A) : p*F k≤(n:ℝ)^k.val*R k.val := by
    unfold F
    split
    next hk =>
      rw [Finset.mul_sum]
      have hCard : Fintype.card (ValidAnchoredInitialLink n (k.val+1) v a c)≤n^k.val := by
        have h := Nat.card_le_card_of_injective
          (fun y : ValidAnchoredInitialLink n (k.val+1) v a c=>y.val) Subtype.val_injective
        have h' := h.trans (anchored_cut_link_card_bound n (k.val+1) a c)
        simpa only [Nat.card_eq_fintype_card,Nat.add_sub_cancel] using h'
      exact (Finset.sum_le_sum (fun y _=>hEach k hk y)).trans (by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (hR k.val))
    next _ => simpa only [mul_zero] using mul_nonneg (by positivity : 0≤(n:ℝ)^k.val) (hR k.val)
  change p*(∑ k : Fin A,F k)≤_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _=>hAll k)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k=>(n:ℝ)^k*R k)]
  have hS := hBound p hp hDen A (20*(q+1)+1) (q+1) (row:ℝ) (Nat.cast_nonneg _)
    hInt.2.2.2.2.1 hDlarge
  simp only [R,Finset.mul_sum] at hS ⊢
  refine le_trans (le_of_eq ?_) hS
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

end
end JSP960.TrueFourCycle


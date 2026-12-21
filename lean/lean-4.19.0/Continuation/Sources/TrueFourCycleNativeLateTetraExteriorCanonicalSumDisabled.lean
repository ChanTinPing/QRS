module

public import TrueFourCycleNativeLateTetraExteriorAllSheets
public import TrueFourCycleNativeLateTetraExteriorFinalScalar
public import TrueFourCycleNativeLateTetraExteriorCanonicalHostDisabled
public import TrueFourCycleNativeLateTetraNamedCanonical
@[expose] public section

/-! Tetra exterior on the genuine shared prefix with an additional fixed
seed face disabled throughout the six physical sweeps. The prefix law
continues to use the complete original pool. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev TetraDisabledOrdinaryActualCfg (n : ℕ) (T₀ : Offer) (V : TetraNativeV n) :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let q := nativeTerminalDepth n
  let H := lowerCommonSteps n
  let seed := tetraNamedSeed V.val
  ∀ h : PrefixTrace H,
    let G := host g h
    let os := seedDisabledCatalog all G T₀
    Option (TetraOrdinaryPrefixHost Unit G os (2*q) q n (sharedUpperRows n)
      seed V.val (tetraNamedBan seed os) (lowerCommonD n))

noncomputable def nativeTetraDisabledOrdinaryPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (cfg : TetraDisabledOrdinaryActualCfg n T₀ V) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let seed := tetraNamedSeed V.val
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T₀
  let ban (h : PrefixTrace H) := tetraNamedBan seed (os h)
  let Q := prefixLaw all H g
  ∑ h∈Q.outcomes,Q.weight h*(∑ u : EffectiveScopedBase (host g h) (os h)
    (2*nativeTerminalDepth n) (ban h),
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (tetraExteriorPrefixMarkerEvent g (nativeC4Strong n) seed V.val os ban
          (lowerCommonD n) cfg h u)).toReal)

set_option maxHeartbeats 15000000 in
theorem eventually_native_tetra_disabled_exterior_actual_prefix_sum :
    ∀ᶠ n : ℕ in atTop,∀ (T₀ : Offer) (V : Fin n→TetraNativeV n)
      (cfg : ∀ i : Fin n,TetraDisabledOrdinaryActualCfg n T₀ (V i)),
      (∑ i : Fin n,nativeTetraDisabledOrdinaryPrefixMass n T₀ (V i) (cfg i))≤(n:ℝ)^(-9/4:ℝ) := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha : 0<a := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hDlarge : ∀ᶠ n : ℕ in atTop,1024≤lowerCommonD n := by
    have hη := sharedCutEta_lower_admissible
    have hN := (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<2*sharedCutEta by linarith [hη.1])).eventually_ge_atTop 1024))
    filter_upwards [hN,eventually_ge_atTop (12:ℕ)] with n hn h12
    exact hn.trans (integer_cut_polynomial_corridor hη.1.le (by norm_num [sharedCutEta]) h12).2.2.1
  let K : ℝ := 2*27^20*2^43*252*(6:ℝ)^20*Real.exp 336
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ (show 0<a/4 by positivity) hδ,
    hDlarge,eventually_native_six_width,native_terminal_integer_bounds,eventually_native_c4_base_data,
    eventually_ge_atTop (12:ℕ),eventually_canonical_tetra_exterior_normalized_series K (by positivity)]
    with n hδn hCorr hDlarge hW hInt hBase hn hBound
  intro T₀ V cfg
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T₀
  let q := nativeTerminalDepth n
  let row := sharedUpperRows n
  let cap := nativeSixWidth n
  let D := lowerCommonD n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let α := paidWindowMass D 1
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
  let P (b s : ℕ) := (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^(b+s-443)/((b+s-443).factorial:ℝ))
  let R := 2*(∑ b∈Finset.range (20*(q+1)+1),∑ s∈Finset.range (q+1),
        ((n:ℝ)*(27^3*(n:ℝ))^b*(27^20*(2*(8+(b:ℝ)))^43))*
          (p^(9+2*b)*((252:ℝ)*((3*(row:ℝ))^s*P b s))))
  have hEach (i : Fin n) : nativeTetraDisabledOrdinaryPrefixMass n T₀ (V i) (cfg i)≤R := by
    let seed := tetraNamedSeed (V i).val
    let ban (h : PrefixTrace H) := tetraNamedBan seed (os h)
    have hSix : seed.card=6 := tetraNamedSeed_card (V i).val (V i).property.1
    have hInit : (V i).val.card≤2*seed.card := by rw [hSix,(V i).property.1]; decide
    have hCap : seed.card+1+2*(20*(q+1)+1)≤cap := by
      rw [hSix]
      unfold cap nativeSixWidth
      dsimp only [q]
      omega
    exact tetra_exterior_against_actual_accepted_prefix all g good H cap hN hm' hδn.1 hell hTrack
      hCanon hSmall (2*q) q n row (by omega) hInt.2.2.1 seed hSix (V i).val
      (tetraNamedSeed_sparse (V i).val (V i).property.1.le) hInit os ban D hDlarge (cfg i) hCap
  have hS := hBound p hp hDen (20*(q+1)+1) (q+1) (row:ℝ) (Nat.cast_nonneg _)
    hInt.2.2.2.2.1 hDlarge
  calc
    _ ≤ ∑ _ : Fin n,R := Finset.sum_le_sum (fun i _=>hEach i)
    _ = (n:ℝ)*R := by simp
    _ ≤ _ := by
      refine le_trans ?_ hS
      unfold R P
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      apply le_of_eq
      rw [mul_pow (2:ℝ) (8+(b:ℝ))]
      unfold K
      ring

end
end JSP960.TrueFourCycle

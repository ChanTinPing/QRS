module

public import TrueFourCycleNativeInitialActualAnnealed
public import TrueFourCycleNativeTerminalCanonicalNoise
public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! Canonical actual integer prefix result for the initial physical
defect. This bounds the one oriented open-link signed sector only;
it does not include the first defect created later in the scan. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookSingleSurvival.IntegerCut
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (N L v a b : ℕ) : Fintype (InitialAdditionalEdgeTemplates N L v a b) := by
  unfold InitialAdditionalEdgeTemplates ValidAnchoredInitialLink
  exact Fintype.ofFinite _

set_option maxHeartbeats 3100000 in
theorem eventually_native_initial_stopped_scalar :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
      (12*(lowerCommonD n)^3*p^5*5)*(4^6*(6:ℕ).factorial*Real.exp 1)^2*
        (1+2*lowerCommonD n)^3960≤(n:ℝ)^(-49/20:ℝ) := by
  let C : ℝ := 12*5*(4^6*(6:ℕ).factorial*Real.exp 1)^2
  have hAbs := eventual_const_rpow_absorption (c:=C)
    (a:=(-99/200:ℝ)*5+(1/1000000:ℝ)*3963) (b:=(-49/20:ℝ)) (by norm_num)
  have hP := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta-1)
    (b:=(-99/100:ℝ)) (by norm_num [sharedCutEta])
  have hQ := eventual_const_rpow_absorption (c:=9) (a:=2*sharedCutEta)
    (b:=(1/1000000:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hAbs,hP,hQ,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)]
    with n hAbs hP hQ hNum hn
  intro p hp hDen
  let N := (n:ℝ)
  let D := lowerCommonD n
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN₀ : 0<N := by linarith
  have hD : 1≤D := hNum.1
  have hDhi : D≤4*N^(2*sharedCutEta) := hNum.2.1
  have hPP : p^2≤N^(-99/100:ℝ) := by
    have hh : N*p^2 / N≤2*D / N := (div_le_div_iff_of_pos_right hN₀).mpr hDen
    calc
      p^2 = N*p^2/N := by field_simp
      _ ≤ 2*D/N := hh
      _ ≤ (8*N^(2*sharedCutEta))/N :=
        (div_le_div_iff_of_pos_right hN₀).mpr (by linarith only [hDhi])
      _ = 8*N^(2*sharedCutEta-1) := by
        rw [mul_div_assoc,div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add hN₀]
        ring_nf
      _ ≤ _ := hP
  have hPv : p≤N^(-99/200:ℝ) := by
    refine (pow_le_pow_iff_left₀ hp (by positivity) (by decide : 2≠0)).mp ?_
    rw [←Real.rpow_mul_natCast hN₀.le,show (-99/200:ℝ)*(2:ℕ)=-99/100 by norm_num]
    exact hPP
  have hQv : 1+2*D≤N^(1/1000000:ℝ) := by
    have h₁ := Real.one_le_rpow hN (show 0≤2*sharedCutEta by
      have := sharedCutEta_lower_admissible.1; positivity)
    exact (show 1+2*D≤9*N^(2*sharedCutEta) by linarith only [hDhi,h₁]).trans hQ
  have hD' : 0≤D := by linarith
  have hB : D^3*(1+2*D)^3960≤(1+2*D)^3963 := by
    rw [show (3963:ℕ)=3+3960 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD' (by linarith) _) (by positivity)
  let U := (1+2*D)^3960
  calc
    _ = C*(p^5*(D^3*(1+2*D)^3960)) := by
      change (12*D^3*p^5*5)*(4^6*(6:ℕ).factorial*Real.exp 1)^2*U = C*(p^5*(D^3*U))
      clear_value U
      unfold C
      ring
    _ ≤ C*((N^(-99/200:ℝ))^5*(N^(1/1000000:ℝ))^3963) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hp hPv _)
        (hB.trans (pow_le_pow_left₀ (by positivity) hQv _)) (by positivity) (by positivity)) (by unfold C; positivity)
    _ = C*N^((-99/200:ℝ)*5+(1/1000000:ℝ)*3963) := by
      rw [←Real.rpow_mul_natCast hN₀.le,←Real.rpow_mul_natCast hN₀.le,←Real.rpow_add hN₀]
      norm_num
    _ ≤ _ := hAbs

set_option maxHeartbeats 4100000 in
theorem eventually_canonical_native_initial_stopped_sector :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a b : ℕ) (t₀ t₁ t₂ : ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let M := 2*nativeTerminalDepth n
      let P := prefixLaw all H g
      (∑ j∈Finset.range M,∑ c : InitialAdditionalEdgeTemplates n (j+1) v a b,
        ∑ w∈P.outcomes,P.weight w*
          actualPrefixInitialStoppedScore n nativeC4CutA all g (nativeC4Strong n)
            T H (j+1) v a b t₀ t₁ t₂ c w) ≤ (n:ℝ)^(-49/20:ℝ) := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha := native_c4_cut_a_pos
  have hThin := native_c4_cut_a_thin
  have hCut := eventually_actual_prefix_initial_stopped_sector ha hThin
  have hδ := canonical_row_delta_eventual ha
  have hC := eventually_shared_c4_padded_corridor δ (show 0<a/4 by positivity) hδ
  filter_upwards [hCut,hδ,hC,eventually_native_six_width,eventually_native_c4_base_data,
    eventually_native_initial_stopped_scalar,eventually_ge_atTop (12:ℕ)] with
    n hCut hδn hC hWidth hBase hScalar hn
  intro T v u w t₀ t₁ t₂ all g H M P
  let cap := nativeSixWidth n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hη := sharedCutEta_lower_admissible
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges hη.1.le (by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hM
  have hM₀ : 0<lowerCommonM₀ n := by linarith only [hm,Nat.cast_nonneg (α:=ℝ) H]
  have hp : 0≤p := by unfold p paddedPrefixDensity; positivity
  have hE : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hT := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨hSmall,hD,hR⟩ := hC cap hWidth
  have hDen : (n:ℝ)*p^2≤2*lowerCommonD n := hR.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (11/10:ℝ)≤2) (by linarith : 0≤lowerCommonD n))
  have hCap : 5+2*M≤cap := by unfold M cap nativeSixWidth; omega
  have h := hCut all g (nativeC4Strong n) T cap H M v u w t₀ t₁ t₂ hm hδn.1 hE hT hCanon
    hSmall hCap hDen
  exact h.trans (hScalar p hp hDen)

end
end JSP960.TrueFourCycle

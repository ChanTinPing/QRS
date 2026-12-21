module

public import TrueFourCycleNativeInitialRawRosterTail
public import TrueFourCycleNativeInitialActualRawLoss
@[expose] public section

/-! Remove the common raw-reach cutoff from the complete finite
initial-defect price on the actual accepted prefix. The evaluator
still uses its original finite depth; the analogous long genuine
effective-covariance expansion is a different object. -/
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

def actualPrefixInitialUnrestrictedScore (n : ℕ) (α : ℝ) (all : Finset Offer) (g : Graph)
    (good : ℕ→Graph→Prop) (T : Offer) (steps L v a b : ℕ)
    (t₀ t₁ t₂ : ℝ) (c : InitialAdditionalEdgeTemplates n L v a b) (w : PrefixTrace steps) : ℝ := by
  classical
  exact if h : 2≤L ∧ faceEdges T=conePathSeed v c.1.val.val ∧
      bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (initial_extra_template_edges c) w=true ∧
      NativeTerminalEndpoint n α all (host g w) then
    actualUnrestrictedInitialCoreScore h.2.2.2 c h.1 h.2.1
      ((by simpa [bareSeed] using h.2.2.1 : traceGood good 0 g w ∧
      initial_extra_template_edges c⊆(host g w).toFinset).2) t₀ t₁ t₂
  else 0

set_option maxHeartbeats 3800000 in
theorem eventually_canonical_native_initial_raw_difference (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a b : ℕ) (t₀ t₁ t₂ : ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let M := 2*nativeTerminalDepth n
      let P := prefixLaw all H g
      let U := actualPrefixInitialUnrestrictedScore n nativeC4CutA all g (nativeC4Strong n) T H
      let S := actualPrefixInitialStoppedScore n nativeC4CutA all g (nativeC4Strong n) T H
      (∑ j∈Finset.range M,∑ c : InitialAdditionalEdgeTemplates n (j+1) v a b,
        ∑ w∈P.outcomes,P.weight w*|U (j+1) v a b t₀ t₁ t₂ c w-S (j+1) v a b t₀ t₁ t₂ c w|)≤(n:ℝ)^(-A) := by
  classical
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hC := eventually_shared_c4_padded_corridor δ (show 0<a/4 by positivity) hδ
  have hP := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta) (b:=1) (by norm_num [sharedCutEta])
  filter_upwards [hδ,hC,eventually_native_six_width,eventually_native_c4_base_data,
    eventually_native_effective_initial_raw_roster_tail A,hP,native_terminal_integer_bounds,
    eventually_ge_atTop (12:ℕ)] with n hδn hC hWidth hBase hTail hP hNumeric hn
  intro T v u w t₀ t₁ t₂ all g H M P U S
  let cap := nativeSixWidth n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let price := actualInitialHostRawCutoffPrice n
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
  have hP₁ : p≤1 := by
    have hG : 2*lowerCommonD n≤(n:ℝ) := by
      rw [Real.rpow_one] at hP
      exact (show 2*lowerCommonD n≤_ by linarith only [hNumeric.2.1]).trans hP
    have hh : (n:ℝ)*p^2≤(n:ℝ)*1^2 := by rw [one_pow,mul_one]; exact hDen.trans hG
    exact (pow_le_pow_iff_left₀ hp zero_le_one (by decide : 2≠0)).mp (le_of_mul_le_mul_left hh hn₀)
  have hPrice : 0≤price := by unfold price actualInitialHostRawCutoffPrice; positivity
  have hCap : 5+2*M≤cap := by unfold M cap nativeSixWidth; omega
  have hTail' : (∑ j∈Finset.range M,(n:ℝ)^j*((j:ℝ)+3)^2*p^(5+2*j))*price ≤ (n:ℝ)^(-A) := by
    simpa only [M,price,actualInitialHostRawCutoffPrice,mul_assoc] using (hTail p hp hP₁ hDen)
  rw [Finset.sum_mul] at hTail'
  refine le_trans ?_ hTail'
  apply Finset.sum_le_sum
  intro j hj
  have hjM := Finset.mem_range.mp hj
  let L := j+1
  let Q := InitialAdditionalEdgeTemplates n L v u w
  let f := fun (c : Q) z=>|U L v u w t₀ t₁ t₂ c z-S L v u w t₀ t₁ t₂ c z|
  change (∑ c : Q,∑ z∈P.outcomes,P.weight z*f c z)≤_
  by_cases hL : 2≤L
  · have hSize : 3+2*(L-1)+2≤cap := by dsimp [L]; omega
    have h := actual_prefix_weighted_initial_stopped_mass all g (nativeC4Strong n) cap H hn₀ hm hδn.1 hE
      hT hCanon hSmall n L v u w hL hSize f price hPrice
    have hZero (c : Q) (z : PrefixTrace H) (_ : z∈P.outcomes) :
        bareSeed (host g) (fun w=>decide (traceGood (nativeC4Strong n) 0 g w))
          (initial_extra_template_edges c) z=false → f c z=0 := by
      intro hz
      simp [f,U,S,actualPrefixInitialUnrestrictedScore,actualPrefixInitialStoppedScore,hz]
    have hBound (c : Q) (z : PrefixTrace H) (_ : z∈P.outcomes) :
        bareSeed (host g) (fun w=>decide (traceGood (nativeC4Strong n) 0 g w))
          (initial_extra_template_edges c) z=true → f c z≤price := by
      intro _
      unfold f U S actualPrefixInitialUnrestrictedScore actualPrefixInitialStoppedScore
      split <;> rename_i he
      · exact actual_initial_host_guard_removal he.2.2.2 ha.le (by omega) c he.1 he.2.1 _ t₀ t₁ t₂
      · simpa only [sub_self,abs_zero] using hPrice
    have z := h hZero hBound
    change _ ≤ ((n^(L-1)*(L+2)^2:ℕ):ℝ)*(p^(3+2*(L-1)+2)*price) at z
    refine z.trans_eq ?_
    dsimp only [L]
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show 3+2*j+2=5+2*j by omega]
    ring
  · have hz (c : Q) (z : PrefixTrace H) : f c z=0 := by
      simp [f,U,S,actualPrefixInitialUnrestrictedScore,actualPrefixInitialStoppedScore,hL]
    simp only [hz,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (by positivity) hPrice

set_option maxHeartbeats 3100000 in
theorem eventually_canonical_native_initial_unrestricted_sector :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a b : ℕ) (t₀ t₁ t₂ : ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let M := 2*nativeTerminalDepth n
      let P := prefixLaw all H g
      (∑ j∈Finset.range M,∑ c : InitialAdditionalEdgeTemplates n (j+1) v a b,
        ∑ w∈P.outcomes,P.weight w*
          actualPrefixInitialUnrestrictedScore n nativeC4CutA all g (nativeC4Strong n)
            T H (j+1) v a b t₀ t₁ t₂ c w) ≤ 2*(n:ℝ)^(-49/20:ℝ) := by
  filter_upwards [eventually_canonical_native_initial_raw_difference (49/20),
    eventually_canonical_native_initial_stopped_sector] with n hD hS
  intro T v a b s t u all g H M P
  let F := actualPrefixInitialUnrestrictedScore n nativeC4CutA all g (nativeC4Strong n) T H
  let G := actualPrefixInitialStoppedScore n nativeC4CutA all g (nativeC4Strong n) T H
  have hA := hD T v a b s t u
  have hB := hS T v a b s t u
  rw [two_mul]
  refine le_trans ?_ (add_le_add (by simpa only [neg_div] using hA) hB)
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro w hw
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (show F (j+1) v a b s t u c w ≤
    |F (j+1) v a b s t u c w-G (j+1) v a b s t u c w|+G (j+1) v a b s t u c w by
      rw [←sub_le_iff_le_add]
      exact le_abs_self _) (P.weight_nonneg w hw)


end
end JSP960.TrueFourCycle

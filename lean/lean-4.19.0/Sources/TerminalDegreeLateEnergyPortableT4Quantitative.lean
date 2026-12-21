module

public import TerminalDegreeLateEnergyPortableT4Suffix
public import TerminalDegreeLateEnergyPortableWheel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Catalog WitnessMass OffPathEnvelope FirstMoment PrefixMixture PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1500000 in
theorem t4_portable_original_positive_quantitative {a η : ℝ} (ha0 : 0<a)
    (hη : 0<η) (hη1 : η≤1/2) (haη : a≤2*η)
    (j kFuel : ℕ) (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hkFuel : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(kFuel:ℝ))
    (guard : ℕ→ℕ→Graph→Prop)
    (hGood : ∀ n i G, guard n i G → portableLiveRowGuard η n ((n:ℝ)^(-a)) i G)
    (hGoodW : ∀ n G, guard n (actualCut η n) G →
      wheelGuard n (actualCut η n) (2^(j+1)-3) (n.choose 2:ℝ) ((n:ℝ)^(-a/4)) (actualCut η n) G)
    (q : ℝ) (hq : 0≤q)
    (hPass : ∀ᶠ n : ℕ in atTop, 1-5*(n:ℝ)^(-q) ≤ guardedSeedSurvival (physicalCompleteOffers n) ∅
      (guard n) (actualCut η n) 0 (physicalCompleteGraph n)) :
    ∀ᶠ n : ℕ in atTop,
      let x := (n:ℝ)
      let H := actualCut η n
      let m₀ := lowerCommonM₀ n
      let m := m₀-3*(H:ℝ)
      let p := m/m₀
      let D := actualCodegreeTarget η n
      let Q := benchmark D 1
      let d := t4Depth q n
      let δ := x^(-a)
      let ε := 3*x^(-a/4)
      let ρ := 5*x^(-q)
      let Y := x^(2*η)
      ∀ (F : Finset Edge),2≤F.card →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ (v : ℕ) (labels : Fin v→ℕ), let U := Finset.univ.image labels
      (∀ e∈F,e.1∈U ∧ e.2∈U) →
      let k := F.card
      let β := (k:ℝ)*((1+δ)/(1-δ))
      let b := 3*β/m
      let cap := k+6*d+1
      let S := uniformSpreadMultiplier cap H Y δ m₀
      let C := ((U.card:ℝ)^2 + (((16:ℝ)*((v:ℝ)+4))/((3:ℝ)/4)^2)*(scale D)^27)
      let R := (k:ℝ)^2*(x^(-q)*S*p^k+S*p^(k+1)*C)
      spreadLoss cap Y δ≤1 → b<1 →
      (1-ε)^k*Q^k*(p^(β/(1-b))-ρ)-R ≤ t4OriginalPositive n F ∧
      t4OriginalPositive n F≤(1+ε)^k*Q^k*(S*p^k)+R+ρ := by
  classical
  have hr := ((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  have hδ := ((tendsto_rpow_neg_atTop ha0).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hPass,t4_portable_cut_suffix_sandwich ha0 hη hη1 haη j kFuel hj hSize hkFuel,
    hr,hδ,eventually_ge_atTop (12:ℕ)] with n hPass hLocal hrN hδN hn
  intro x H m₀ m p D Q d δ ε ρ Y F hF2 hFstart hFree v labels U hKnow k β b cap S C R hLoss hb
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let good := guard n
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hCorr := wheel_integerCut_corridor hn hη.le hη1 H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<m := (div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)).trans_le hCorr.1
  have hY0 : 0<Y := Real.rpow_pos_of_pos hx _
  have hDc : D=wheelCutDensity n m₀ H := rfl
  have hD0 : 0<D := by rw [hDc]; exact hY0.trans_le hCorr.2.2.1
  have hDhi : D≤x := hDc.symm ▸ hCorr.2.2.2
  have hDcal : D=x*p^2 := by rw [hDc]; rfl
  have hp : 0≤p := by
    dsimp [p]
    exact div_nonneg hm.le (hm.le.trans hCorr.2.1)
  have hδ0 : 0≤δ := by positivity
  have hε1 : ε≤1 := by
    have hr : x^(-a/4)<1/4 := by
      change (n:ℝ)^(-(a/4)) < (1:ℝ)/4 at hrN
      simpa only [neg_div] using hrN
    change 3*x^(-a/4)≤1
    linarith
  have hS0 : 0≤S := Real.exp_nonneg _
  have hSpread := uniform_spread_from_tracking T good G cap H m₀ Y δ hm hY0 hδ0 hLoss
    (fun i Z hZ=>by
      obtain ⟨hI,hA,hR⟩ := hGood n i Z hZ
      exact t4_arbitrary_cut_good_rows hη.le hη1 n hn a i Z hI hA hR)
  have hLow := t4_portable_guarded_seed_lower hη hη1 n hn a F hFstart hδN good (hGood n) ρ hPass hb
  have hHigh := hSpread F (by dsimp [cap,k]; omega)
  have hTail := t4_depth_collision_tail q hq (by omega : 3≤n) hD0 hDhi
    (Nat.floor_le (by positivity : 0≤2*D))
  let B : ℕ := ⌊2*D⌋₊
  have hBudget := t4_risk_prefix_bound T good H G F U labels d n B D p S hD0 hp hS0 hDcal hSpread
  have hBudget' : prefixValue T good (t4Risk F U labels d n B D) H 0 G≤R := by
    refine hBudget.trans ?_
    dsimp only [R]
    have hTail' : 2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d) ≤ x^(-q) := by
      rw [←mul_assoc]
      exact hTail
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hTail' hS0) (pow_nonneg hp k)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity)
  have hLocal' (Z : Graph) (hZ : good H Z) (hFZ : F⊆Z.toFinset) :=
    hLocal Z (hGood n H Z hZ).2.1 (hGood n H Z hZ).2.2 (hGoodW n Z hZ) F hFZ hF2 v labels hKnow hFree d (t4Depth_pos q hq (by omega))
  have hM := t4_prefix_probability_sandwich T good H G F U labels d n B D ε hLocal'
  have hMix := mixed_terminal_probability_eq_one_rank T H G (completeInitial_nodup n) (t4SeedHit F)
    (Fintype.equivFin (OfferType T.toList)).symm
  change _=t4OriginalPositive n F at hMix
  dsimp only at hM
  rw [hMix] at hM
  have hLo := mul_le_mul_of_nonneg_left hLow
      (show 0≤(1-ε)^k*Q^k from mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1) _)
        (pow_nonneg (benchmark_pos hD0.le (by norm_num)).le _))
  have hHi := mul_le_mul_of_nonneg_left hHigh
      (show 0≤(1+ε)^k*Q^k from mul_nonneg (pow_nonneg (by positivity) _)
        (pow_nonneg (benchmark_pos hD0.le (by norm_num)).le _))
  change (1-ε)^k*Q^k*(p^(β/(1-b))-ρ)≤ (1-ε)^k*Q^k*guardedSeedSurvival T F good H 0 G at hLo
  change (1+ε)^k*Q^k*guardedSeedSurvival T F good H 0 G≤(1+ε)^k*Q^k*(S*p^k) at hHi
  change 1-ρ≤guardedSeedSurvival T ∅ good H 0 G at hPass
  exact ⟨by linarith only [hM.1,hLo,hBudget'],by linarith only [hM.2,hHi,hBudget',hPass]⟩


#print axioms t4_portable_original_positive_quantitative
end
end JSP960.BookPrivateCavity.SameM

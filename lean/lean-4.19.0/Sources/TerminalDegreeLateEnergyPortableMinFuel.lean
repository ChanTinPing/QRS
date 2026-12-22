module

public import TerminalDegreeLateEnergyMinFuel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open MeasureTheory Set Filter Topology JSP960.BookPrivateCavity
open Catalog Replay Eager PrefixMixture DepthReady FuelChoice PreparedCalibration PriorCompetition PathLayout
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.JointRankLaw
open WitnessMass OffPathEnvelope FirstMoment PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
universe u
set_option maxHeartbeats 1200000 in
theorem degree_late_arbitrary_cut_local_cavity_min_fuel {a η : ℝ} (ha : 0<a) (hη : 0<η)
    (hη1 : η≤1/2) (haε : a≤2*η) (j k : ℕ) (hj : 3≤2^(j+1))
    (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t∈os.toFinset,Eligible g t),
      let x := (N:ℝ)
      let H := JSP960.BookSingleSurvival.IntegerCut.actualCut η N
      let D := wheelCutDensity N (N.choose 2:ℝ) H
      let ε := 3*x^(-a/4)
      (∀ t,Eligible g t → t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(j+1)-3) (N.choose 2:ℝ) (x^(-a/4)) H g →
      ∀ (Root : Type u) [Fintype Root] [DecidableEq Root] [Nonempty Root] (d minFuel : ℕ),0<d →
      let B := ⌊2*D⌋₊
      (∀ e : CutEdge g,((physicalCatalog g os.toFinset _hw).offers e).card≤B) ∧
      ∃ fuel : ℕ, minFuel≤fuel+1 ∧
        Fintype.card (OfferType os)≤fuel+1 ∧ d≤fuel+1 ∧
        ∀ (e : Root→CutEdge g),
        (∀ X : Layout Root os fuel,
          (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
          ∀ get : Address Root g os fuel→ℝ,
          pathConditions get (fuel+1) (rootCall X.r {e X.r}) 1 (X.stem++X.left) →
          pathConditions get (fuel+1) (rootCall X.s {e X.s}) 1 (X.stem++X.right) →
          SiteCalibrated X (fun r=>{e r}) D (fuel+1)) ∧
        let Q := benchmark D 1
        let mass := ∏ tag : Root,(callMass (rootCall (L:=fuel) (os:=os) tag {e tag}) (fuel+1) 1).toReal
        (1-ε)^(Fintype.card Root)*Q^(Fintype.card Root)≤mass ∧ mass≤(1+ε)^(Fintype.card Root)*Q^(Fintype.card Root) := by
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsem := eventually_integerCut_semigroup ha (show 0<a/16 by positivity) hη hη1
    (by linarith) j k hj hSize hk
  have hSt := hcast.eventually (eventually_banned_scalar_stability ha)
  have hLog := hcast.eventually (Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop
    (show 0<a/16 by positivity)) (show (0:ℝ)<1 by norm_num))
  have hD4 := hcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hr := (tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp hcast
  have hR := hr.eventually (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  have hγ : Tendsto (fun N : ℕ=>Real.exp ((N:ℝ)^(-a/4))/(1-(N:ℝ)^(-a/4))) atTop (𝓝 1) := by
    have hr' : Tendsto (fun N : ℕ=>(N:ℝ)^(-a/4)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using hr
    have hQuotient := (Real.continuous_exp.continuousAt.tendsto.comp hr').div
      (tendsto_const_nhds.sub hr') (by norm_num : (1:ℝ)-0≠0)
    rw [Real.exp_zero, sub_zero, div_one] at hQuotient
    exact hQuotient
  have hg := hγ.eventually (Iio_mem_nhds (show (1:ℝ)<26/25 by norm_num))
  filter_upwards [hsem,hSt,hLog,hD4,hR,hg,eventually_ge_atTop (12:ℕ)] with N hSem hSmall hLogN hDN hRN hG hn
  intro g os hw x H D ε hPool hsort hbound hrow hwheel Root iF iD iN d minFuel hd B
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤N by omega)
  have hx3 : 3≤x := by dsimp [x]; exact_mod_cast (show 3≤N by omega)
  have hScale := wheel_integerCut_corridor hn hη.le hη1 H (show H≤_ by rfl)
  have hDlo : x^a≤D := (Real.rpow_le_rpow_of_exponent_le hx1 haε).trans hScale.2.2.1
  have hDhi : D≤x := hScale.2.2.2
  have hD0 : 0<D := (Real.rpow_pos_of_pos hx _).trans_le hDlo
  have hS0 := (normalizedFinalTime_pos hD0).le
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at hLogN
  have hS := (normalizedFinalTime_le_log hx3 hD0 hDhi).trans hLogN
  let P := x^(a/16)
  let δ := x^(-a)
  let r := x^(-a/4)
  have hP : 0≤P := by positivity
  have hδ : 0≤δ := by positivity
  have hBd := hSmall D (normalizedFinalTime D) P δ 0 hDlo hS0 hS hP le_rfl hδ le_rfl le_rfl (by positivity)
  simp only [zero_div,add_zero,mul_zero,Real.exp_zero,mul_one] at hBd
  obtain ⟨hCnt,hFr,hMin⟩ := physical_counts_from_live_guard g os.toFinset hw hD0 hBd.2.1
    (hDN.trans hDlo) hrow
  have hC (v : CutEdge g) : ((physicalCatalog g os.toFinset hw).offers v).card≤B :=
    Nat.le_floor ((div_le_iff₀ hD0).mp (hCnt v))
  change (N:ℝ)^(-(a/4)) < (1:ℝ)/4 at hRN
  have hr0 : 0<r := Real.rpow_pos_of_pos hx _
  have hr1 : r<1/4 := by dsimp [r,x]; rw [neg_div]; exact hRN
  refine ⟨hC,degree_late_local_cavity_min_fuel g os hw d B minFuel hd D r δ P (26/25) ε hD0
    hr0 hr1
    hδ hP (fun e t ht=>hSem g os hw hPool hsort hbound hrow hwheel (e (Classical.choice iN)) t ht)
      hC hFr hMin ?_ (by norm_num) (by norm_num)
      (by simpa only [Set.mem_Iio] using hG) (by change 2*r<3*r; linarith) ?_⟩
  · have hB : (B:ℝ)/D≤2 := (div_le_iff₀ hD0).mpr (Nat.floor_le (by positivity))
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hB (by positivity)) _) (by positivity)) _).trans_lt hBd.2.2.2.2
  · change 3*r≤1
    linarith


#print axioms degree_late_arbitrary_cut_local_cavity_min_fuel
end
end JSP960.BookPrivateCavity.SameM

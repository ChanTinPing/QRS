module

-- Source only. Free signed main mass on literal wedge universe at the old H.
public import TrueFourCycleAdjacentOpenSamePrivateMain
public import TrueFourCycleAdjacentOpenSignedActualStar
public import TrueFourCycleEffectiveSignedPolylogPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Matrix
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Catalog
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped BigOperators Topology Classical
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

private theorem adjacent_open_horizon_sqrt_payment {D : ℝ} (hD : 0<D) :
    Real.sqrt D*Real.exp (-degreeGateNormHorizon D)≤1 := by
  have hS : degreeGateNormHorizon D=Real.log (1+2*D)/2 := rfl
  rw [hS,show -(Real.log (1+2*D)/2)=-(Real.log (1+2*D)*(1/2)) by ring,
    Real.exp_neg,Real.exp_mul,Real.exp_log (by positivity),←Real.sqrt_eq_rpow,
    ←div_eq_mul_inv,div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.sqrt_le_sqrt (by linarith only [hD.le])

set_option maxHeartbeats 4500000 in
/-- The two unrestricted signed interior matrices use at most the
actual n·degree first spokes and retain the missing endpoint edge mask
in the pushforward. Any fixed subpower is available, not n^.01. -/
theorem eventually_adjacent_open_same_suffix_wedge_main_bound {a v δ : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        ∀ (law : CutEdge g→Measure ℝ), (∀ e,IsProbabilityMeasure (law e)) →
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
        (∀ j : Fin n,((adjacentLocalLiveNbr g j).card:ℝ)≤3*Real.sqrt n*Real.sqrt D) →
        ∀ (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n),
        let M := fun u : GraphVertex g=>
          adjacentOpenSamePrivateMain g u D (effectiveProxyPrivateClampedRatio Γ K D)
        (∑ w : AdjacentWedgeKey n,|adjacentOpenActualSignedStars g hG hN M w|)≤
          1584*(n:ℝ)^((3/2:ℝ)+δ) := by
  obtain ⟨J,hMain⟩ := eventually_adjacent_open_same_suffix_main_bound ha haε hv hvε
  filter_upwards [hMain,effective_signed_polylog_below_power J (show 0<δ/2 by linarith),
    eventually_ge_atTop (12:ℕ)] with n hS hP hn
  intro r g hg hNative D os Γ K hK hPriv law hProb hLaw hDeg hG hN M
  let N := (n:ℝ)
  let S := degreeGateNormHorizon D
  let P := 2*(J:ℝ)*(1+20*Real.log N)^J+2
  have hN₁ : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
  have hN₀ : 0<N := zero_lt_one.trans_le hN₁
  have hD : 0<D :=
    zero_lt_one.trans_le (native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl).1
  have hLog : 0≤Real.log N := Real.log_nonneg hN₁
  have hP₀ : 0≤P := by unfold P; positivity
  have hPW : P^2≤N^δ := by
    have hh : P≤N^(δ/2) := hP
    refine (pow_le_pow_left₀ hP₀ hh 2).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hM (u : GraphVertex g) :
      (∑ i,∑ j,|M u i j|)≤
        (Fintype.card (effectivePhysicalSpoke g u):ℝ)*(528*P^2*Real.exp (-S)) := by
    change effectiveEntryAbsSum (M u)≤_
    exact (hS r g hg hNative K hK hPriv law hProb hLaw u).trans_eq (by ring)
  refine (adjacent_open_actual_signed_stars_mass g hG hN M
    (by positivity : 0≤3*Real.sqrt N*Real.sqrt D) (by positivity : 0≤528*P^2*Real.exp (-S))
    hDeg hM).trans ?_
  have hPay : Real.sqrt D*Real.exp (-S)≤1 := adjacent_open_horizon_sqrt_payment hD
  calc
    _ = (1584*N*Real.sqrt N*P^2)*(Real.sqrt D*Real.exp (-S)) := by ring
    _ ≤ (1584*N*Real.sqrt N*P^2)*1 :=
      mul_le_mul_of_nonneg_left hPay (by positivity)
    _ ≤ 1584*N*Real.sqrt N*N^δ :=
      by rw [mul_one]; exact mul_le_mul_of_nonneg_left hPW (by positivity)
    _ = _ := by
      have hPow : N*Real.sqrt N=N^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
      rw [mul_assoc 1584,hPow,mul_assoc,←Real.rpow_add hN₀]

#print axioms eventually_adjacent_open_same_suffix_wedge_main_bound
end
end JSP960.TrueFourCycle

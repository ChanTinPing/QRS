module

public import TerminalDegreeActualCutBridge
public import TerminalDegreeNativeLimits
@[expose] public section

/-! Literal terminal degree of the actual uniform live-triangle
deletion chain. The only additional input to the finite final window
is the deterministic benchmark-to-nominal calibration. -/
namespace JSP960.TerminalDegreeAdaptive
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
open PreparedWitness PreparedCalibration PathLayout Replay IntegerCut
open GlobalRankLaw RankPermutation Timeline JSP960.CodegreeMomentAssembly HistoryExpectation FirstMoment
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_degree_cut_width :
    ∀ᶠ N : ℕ in atTop, 2*(N:ℝ)^(-canonicalBFLError)≤1/2 := by
  have hx : (0:ℝ)<canonicalBFLError := by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [eventual_const_rpow_absorption (c:=4) (show -canonicalBFLError<0 by linarith)] with N h
  rw [Real.rpow_zero] at h
  linarith

def nativeDegreeLowCut (a : ℝ) (n : ℕ) : ℝ :=
  (1-3*(n:ℝ)^(-a/8))*benchmark (lowerCommonD n) 1*((1-2*(n:ℝ)^(-canonicalBFLError))*(n:ℝ)*t4CutP n)

def nativeDegreeHighCut (a : ℝ) (n : ℕ) : ℝ :=
  (1+3*(n:ℝ)^(-a/8))*benchmark (lowerCommonD n) 1*((1+2*(n:ℝ)^(-canonicalBFLError))*(n:ℝ)*t4CutP n)

set_option maxHeartbeats 2200000 in
theorem native_degree_uniform_terminal_window {a : ℝ}
    (ha : 0<a) (haη : a≤sharedCutEta) (haΓ : a<canonicalBFLGamma)
    {k : ℝ} (hk : 0≤k) (lo hi : ℕ→ℝ)
    (hWin : ∀ᶠ n : ℕ in atTop,lo n≤nativeDegreeLowCut a n ∧ nativeDegreeHighCut a n≤hi n) :
    ∀ᶠ n : ℕ in atTop,
      greedyMean (physicalCompleteOffers n) (fun G=>bit (nativeTerminalDegreeBad n (lo n) (hi n) G))
        (physicalCompleteGraph n).length (physicalCompleteGraph n) ≤ 2*(n:ℝ)^(-k) := by
  classical
  let η := sharedCutEta
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have ha2 : a≤2*sharedCutEta := by change a≤2*η; linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),native_degree_actual_cut_base,native_degree_delta_eventually ha,
    native_degree_cut_width,native_degree_actual_cut_margin ha haη,native_degree_actual_cut_tail haη k,
    t4_degree_prefix_input_bad_small ha haΓ 60 k (η/2) hk (by linarith),
    t4_actual_cut_calibrated_live_catalogue_uniform_fuel ha ha2,hWin]
    with n hn hBase hDelta hNarrow hMargin hTail hBad hCavity hWin
  let T := physicalCompleteOffers n
  let ini := physicalCompleteGraph n
  let D := lowerCommonD n
  let p := t4CutP n
  let q := benchmark D 1
  let δ := (n:ℝ)^(-a/8)
  let err := 3*(n:ℝ)^(-a/4)
  let M := nativeDegreeMenu D
  let J := nativeDegreeJ D
  let R := nativeDegreeTrials D
  let σ := η/2
  let x := 2*(n:ℝ)^(-canonicalBFLError)
  let eTail := (n:ℝ)^(-k)
  let good := nativeDegreeCutGood n a σ 60
  dsimp only at hBase hDelta
  obtain ⟨hD,hp,hp1,hDp,hSmall,hSmall'⟩ := hBase
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hq : 0≤q := (benchmark_pos (by linarith only [hD]) (by norm_num)).le
  have hm : (M:ℝ)≤2*D := Nat.floor_le (by linarith only [hD])
  have hδ : 0≤δ := hDelta.1.le
  have hδ3 : δ≤1/3 := hDelta.2
  have hN : 0≤(n:ℝ)*p := mul_nonneg hn0.le hp.le
  have hAll (G : Graph) (hG : good G=true) :
      prob (suffixLaw T G) (fun r=>nativeTerminalDegreeBad n (lo n) (hi n) (suffixTerminal T G r))≤eTail := by
    obtain ⟨hG',hSize⟩ := (t4ClassicalBit_iff _).mp hG
    have hGeo₀ := complete_accepted_geometry hG'.1.1.2.1
    obtain ⟨hND,_,hGeo⟩ := hGeo₀
    let os := suffixCatalog T G
    let hw := suffixCatalog_eligible T G
    have hV (e : Edge) (he : e∈G.toFinset) : e.1<n ∧ e.2<n := by
      have hb := hGeo e (List.mem_toFinset.mp he)
      exact ⟨hb.1.trans hb.2,hb.2⟩
    have hVR : ∀ O∈os,∀ v∈faceVerts O,v<n := by
      intro O hO v hv
      have hT : O∈T := (mem_filter.mp (by simpa [os,suffixCatalog,liveProposals] using hO : O∈liveProposals T G)).1
      exact mem_range.mp (mem_physicalCompleteOffers.mp hT hv)
    have hRows (u : Fin n) :
        (1-x)*((n:ℝ)*p)≤degree G u.val ∧ (degree G u.val:ℝ)≤(1+x)*((n:ℝ)*p) := by
      have hB := abs_lt.mp (t4_cut_degree_uniform n a G hG' u.val u.isLt)
      change -(x*((n:ℝ)*p))<(degree G u.val:ℝ)-(n:ℝ)*p ∧
        (degree G u.val:ℝ)-(n:ℝ)*p<x*((n:ℝ)*p) at hB
      constructor <;> linarith only [hB.1,hB.2]
    have hDeg (u : Fin n) : (n:ℝ)*p/2≤((degreeSite (degreePhysicalGraph n G) u).card:ℝ) := by
      rw [degree_physical_row_exact G hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
      have hB : (1/2:ℝ)≤1-x := by change x≤1/2 at hNarrow; linarith
      have h' := mul_le_mul_of_nonneg_right hB hN
      exact (show (n:ℝ)*p/2≤(1-x)*((n:ℝ)*p) by linarith only [h']).trans (hRows u).1
    have hh := hCavity G hG' Unit (J+1) (Nat.succ_pos _)
    obtain ⟨hM,ℓ,hF,hJ,hCal⟩ := hh
    have hCal' (e : HostEdge G) :
        (∀ X : Layout Unit os ℓ,
          (X.stem++X.left).length≤J+1 → (X.stem++X.right).length≤J+1 →
          ∀ get : Address Unit G os ℓ→ℝ,
          pathConditions get (ℓ+1) (rootCall X.r ({e}:Finset (HostEdge G))) 1 (X.stem++X.left) →
          pathConditions get (ℓ+1) (rootCall X.s ({e}:Finset (HostEdge G))) 1 (X.stem++X.right) →
          SiteCalibrated X (fun _=>{e}) D (ℓ+1)) ∧
        (1-err)*q≤(callMass (rootCall (L:=ℓ) (os:=os) () ({e}:Finset (HostEdge G))) (ℓ+1) 1).toReal ∧
        (callMass (rootCall (L:=ℓ) (os:=os) () ({e}:Finset (HostEdge G))) (ℓ+1) 1).toReal≤(1+err)*q := by
      have h := hCal (fun _=>e)
      exact ⟨h.1,by simpa [err,q,D] using h.2⟩
    have hSlack := hMargin ((n:ℝ)*p/2) le_rfl
    have hR := degree_native_finite_ratio hw hND 60 50 J R M (ℓ+1)
      hSize hn0 hp hp1 hDp hD hSmall hSmall' (by norm_num) (by norm_num)
      hM hm le_rfl hJ hF hV hVR hDeg hCal' hq hδ hδ3 hSlack
    have hEst : (n:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16)≤eTail := by
      simpa only [R,D,q,δ,eTail,mul_comm (n:ℝ) 4,neg_mul,neg_div] using hTail
    apply native_degree_actual_suffix_event n G hND (fun e he=>(hGeo e he).1)
      (fun e he=>(hGeo e he).2) q δ _ _ eTail
    · intro u
      have hQ : 0≤(1-3*δ)*q := mul_nonneg (by linarith) hq
      have hm := mul_le_mul_of_nonneg_left (hRows u).1 hQ
      apply hWin.1.trans
      unfold nativeDegreeLowCut
      change (1-3*δ)*q*((1-x)*(n:ℝ)*p)≤_
      rwa [mul_assoc (1-x) (n:ℝ) p]
    · intro u
      have hQ : 0≤(1+3*δ)*q := by positivity
      have hm := mul_le_mul_of_nonneg_left (hRows u).2 hQ
      apply le_trans _ hWin.2
      unfold nativeDegreeHighCut
      change _≤(1+3*δ)*q*((1+x)*(n:ℝ)*p)
      rwa [mul_assoc (1+x) (n:ℝ) p]
    · exact hR.trans hEst
  have hPr := native_degree_actual_prefix_bad n 60 a σ eTail hBad
  have hNow := degree_actual_prefix_mixture T ini (completeInitial_nodup n) ini.length
    (lowerCommonSteps n) le_rfl good (nativeTerminalDegreeBad n (lo n) (hi n)) eTail eTail
    (Real.rpow_nonneg hn0.le _) hPr (fun w hw=>hAll (host ini w) hw)
  exact hNow.trans_eq (by unfold eTail; ring)

#print axioms native_degree_uniform_terminal_window
end
end JSP960.TerminalDegreeAdaptive

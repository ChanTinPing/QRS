module

public import CriticalQueryTrueResidualSimplePathsNativeBookFinite
public import CriticalQueryTrueResidualSimplePathsNativeSuffix
public import CriticalQueryTrueResidualSimplePathsNativeFixedNumeric
public import TerminalDegreeActualCut
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open RemovalProcess TerminalInvariants RemovalTerminalLaw BookJointSurvival
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
open PrefixMixture PreparedWitness PreparedCalibration PathLayout Replay IntegerCut
open GlobalRankLaw RankPermutation Timeline CodegreeMomentAssembly HistoryExpectation FirstMoment
open scoped Classical Topology ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_p3_eventually_small {a τ : ℝ} (ha : 0<a) (hτ : 0<τ) :
    ∀ᶠ N : ℕ in atTop,
      2*(N:ℝ)^(-canonicalBFLError)≤τ ∧ canonicalLowerPoolError N a≤τ ∧
      (N:ℝ)^(-a/8)≤τ ∧ 3*(N:ℝ)^(-a/4)≤1/4 := by
  have hEt : (0:ℝ)<canonicalBFLError := by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hD := eventual_const_rpow_absorption (c:=2/τ) (show -canonicalBFLError<0 by linarith)
  have hP := eventual_const_rpow_absorption (c:=2/τ) (show -(a/64)<0 by linarith)
  have hN := eventual_const_rpow_absorption (c:=4/τ) (show (-1:ℝ)<0 by norm_num)
  have hδ := eventual_const_rpow_absorption (c:=1/τ) (show -a/8<0 by linarith)
  have hε := eventual_const_rpow_absorption (c:=12) (show -a/4<0 by linarith)
  filter_upwards [hD,hP,hN,hδ,hε] with N hd hp hn hx he
  rw [div_mul_eq_mul_div,Real.rpow_zero] at hd hp hn hx
  rw [Real.rpow_neg_one] at hn
  rw [Real.rpow_zero] at he
  have hd' := (div_le_iff₀ hτ).mp hd
  have hp' := (div_le_iff₀ hτ).mp hp
  have hn' := (div_le_iff₀ hτ).mp hn
  have hx' := (div_le_iff₀ hτ).mp hx
  refine ⟨by linarith,?_,by linarith,by linarith⟩
  change (N:ℝ)^(-(a/64))+2/(N:ℝ)≤τ
  have hL : (N:ℝ)^(-(a/64))≤τ/2 := by linarith only [hp']
  have hR : 2*(N:ℝ)⁻¹≤τ/2 := by linarith only [hn']
  rw [show (2:ℝ)/(N:ℝ)=2*(N:ℝ)⁻¹ from div_eq_mul_inv _ _]
  exact (add_le_add hL hR).trans_eq (by ring)

set_option maxHeartbeats 2200000 in
theorem native_p3_suffix_good_cut {a τ : ℝ}
    (ha : 0<a) (haη : a≤sharedCutEta) (hτ : 0<τ) (hτ' : τ≤1/12) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph),
      t4ActualGood n a (lowerCommonSteps n) G →
      ¬t4RootedBoundedSizeBad 152 (sharedCutEta/2) n G →
      ¬canonicalAllPairBad n (a/64) (lowerCommonSteps n) G →
      prob (suffixLaw (physicalCompleteOffers n) G)
        (fun r=>nativeTerminalP3Bad n ((1-10*τ)*nativeP3Scale n) ((1+10*τ)*nativeP3Scale n)
          (suffixTerminal (physicalCompleteOffers n) G r))≤(n:ℝ)^(-k) := by
  classical
  have ha2 : a≤2*sharedCutEta := by linarith [sharedCutEta_lower_admissible.1]
  filter_upwards [eventually_ge_atTop (12:ℕ),native_degree_actual_cut_base,native_degree_delta_eventually ha,
    native_p3_actual_cut_margin ha haη,native_p3_actual_cut_tail haη k,
    native_p3_fixed_window_numeric hτ,native_p3_eventually_small ha hτ,
    t4_actual_cut_calibrated_live_catalogue_uniform_fuel ha ha2]
    with n hn hBase hδBase hMargin hTail hSmall hTol hCavity
  intro G hG hSize hAllPair
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let D := lowerCommonD n
  let p := t4CutP n
  let q := benchmark D 1
  let δ := (n:ℝ)^(-a/8)
  let err := 3*(n:ℝ)^(-a/4)
  let M := nativeDegreeMenu D
  let J := nativeDegreeJ D
  let R := nativeP3Trials D
  let σ := sharedCutEta/2
  let d := (n:ℝ)*p
  let μ := d*D
  obtain ⟨hD,hp,hp1,hDp,hShort,hShort'⟩ := hBase
  obtain ⟨hδ,hδ3⟩ := hδBase
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hD0 : 0<D := by change 1≤D at hD; linarith
  have hd : 0<d := mul_pos hn0 hp
  have hμ : 0<μ := mul_pos hd hD0
  have hq : 0<q := benchmark_pos hD0.le (by norm_num)
  have hM' : (M:ℝ)≤2*D := Nat.floor_le (by positivity)
  have hε0 : 0≤err := by positivity
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hG.1.1.2.1
  have hCanon (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hV (e : Edge) (he : e∈G.toFinset) : e.1<n ∧ e.2<n := by
    have hb := hGeo e (List.mem_toFinset.mp he)
    exact ⟨hb.1.trans hb.2,hb.2⟩
  have hVR : ∀ O∈os,∀ v∈faceVerts O,v<n := by
    intro O hO v hv
    have hT : O∈T := (mem_filter.mp (by simpa [os,suffixCatalog,liveProposals] using hO : O∈liveProposals T G)).1
    exact mem_range.mp (mem_physicalCompleteOffers.mp hT hv)
  have hRows (u : Fin n) :
      (1-τ)*d≤degreeReal (degreePhysicalGraph n G) u ∧
      degreeReal (degreePhysicalGraph n G) u≤(1+τ)*d := by
    change (1-τ)*d≤((degreeSite (degreePhysicalGraph n G) u).card:ℝ) ∧
      ((degreeSite (degreePhysicalGraph n G) u).card:ℝ)≤(1+τ)*d
    rw [degree_physical_row_exact G hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
    have hB := abs_lt.mp (t4_cut_degree_uniform n a G hG u.val u.isLt)
    change -(2*(n:ℝ)^(-canonicalBFLError)*d)<(degree G u.val:ℝ)-d ∧
      (degree G u.val:ℝ)-d<2*(n:ℝ)^(-canonicalBFLError)*d at hB
    have hT := mul_le_mul_of_nonneg_right hTol.1 hd.le
    constructor <;> linarith only [hB.1,hB.2,hT]
  have hCodeg (u v : Fin n) (huv : u≠v) :
      (1-τ)*D≤residualRawTwoWalks (degreePhysicalGraph n G) u v ∧
      residualRawTwoWalks (degreePhysicalGraph n G) u v≤(1+τ)*D := by
    unfold residualRawTwoWalks
    rw [p3_physical_codegree_exact hCanon u v huv]
    have hc := canonical_terminal_pool_corridor hn a G hAllPair _ (mem_range.mpr u.isLt)
      _ (mem_range.mpr v.isLt) (fun h=>huv (Fin.ext h))
    have ht := mul_le_mul_of_nonneg_right hTol.2.1 hD0.le
    change (1-τ)*D≤_ ∧ _≤(1+τ)*D
    change (1-canonicalLowerPoolError n a)*D≤_ ∧ _≤(1+canonicalLowerPoolError n a)*D at hc
    constructor <;> linarith only [hc.1,hc.2,ht]
  have hB (u v : Fin n) (huv : u≠v) :
      (hostHits (degreePhysicalGraph n G) u (neighbors (degreePhysicalGraph n G) v)).card≤M := by
    apply (Nat.le_floor_iff (show 0≤2*D by positivity)).mpr
    have hc := (hCodeg u v huv).2
    unfold residualRawTwoWalks at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) hD0.le)
  have hPool (x z : Fin n) (hxz : x≠z) :=
    p3_physical_pool_window x z hxz d D τ M hd.le hD0.le hτ.le (by linarith) (hRows z)
      hCodeg hB ⟨hSmall.1,hSmall.2.1,hSmall.2.2.1⟩
  have hCenter : μ*q^3=nativeP3Scale n := by
    change D=(n:ℝ)*p^2 at hDp
    unfold nativeP3Scale
    change d*D*q^3=(n:ℝ)^2*p^3*q^3
    rw [hDp]
    dsimp only [d]
    ring
  have hBaseDen (x z : Fin n) (hxz : x≠z) :
      (n:ℝ)^2*p^3/2≤((p3PhysicalSeedPool n G x z).card:ℝ) := by
    have he : (n:ℝ)^2*p^3=μ := by change D=(n:ℝ)*p^2 at hDp; dsimp only [μ,d]; rw [hDp]; ring
    rw [he]
    exact (show μ/2≤(1-6*τ)*μ by nlinarith only [mul_le_mul_of_nonneg_right hτ' hμ.le]).trans
      (hPool x z hxz).1
  have hDen (x z : Fin n) (hxz : x≠z) : (p3PhysicalSeedPool n G x z).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0<(n:ℝ)^2*p^3/2 by positivity).trans_le (hBaseDen x z hxz)))
  have hWinLo (x z : Fin n) (hxz : x≠z) :
      (1-10*τ)*nativeP3Scale n≤(1-3*δ)*q^3*((p3PhysicalSeedPool n G x z).card:ℝ) := by
    have hδτ : δ≤τ := hTol.2.2.1
    have hQ : 0≤(1-3*δ)*q^3 := mul_nonneg (by linarith) (pow_nonneg hq.le _)
    have hL : 1-10*τ≤(1-3*δ)*(1-6*τ) := by
      nlinarith only [hδτ,hτ, mul_nonneg (show 0≤δ from hδ.le) hτ.le]
    calc
      _ ≤ (1-3*δ)*q^3*((1-6*τ)*μ) := by
        rw [←hCenter]
        have h := mul_le_mul_of_nonneg_right hL (mul_nonneg hμ.le (pow_nonneg hq.le 3))
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPool x z hxz).1 hQ
  have hWinHi (x z : Fin n) (hxz : x≠z) :
      (1+3*δ)*q^3*((p3PhysicalSeedPool n G x z).card:ℝ)+2*(M:ℝ)^2≤(1+10*τ)*nativeP3Scale n := by
    have hδτ : δ≤τ := hTol.2.2.1
    have hQ : 0≤(1+3*δ)*q^3 := by positivity
    have hL : (1+3*δ)*(1+3*τ)+τ≤1+10*τ := by
      nlinarith only [hδτ,hτ,mul_le_mul_of_nonneg_right hδτ hτ.le,
        mul_le_mul_of_nonneg_right hτ' hτ.le]
    have hM : 2*(M:ℝ)^2≤τ*nativeP3Scale n := hSmall.2.2.2
    calc
      _ ≤ (1+3*δ)*q^3*((1+3*τ)*μ)+τ*nativeP3Scale n :=
        add_le_add (mul_le_mul_of_nonneg_left (hPool x z hxz).2 hQ) hM
      _ ≤ _ := by
        rw [←hCenter]
        have h := mul_le_mul_of_nonneg_right hL (mul_nonneg hμ.le (pow_nonneg hq.le 3))
        nlinarith only [h]
  have hC := hCavity G hG (Fin 3) (3*J+1) (by omega)
  obtain ⟨hM,ell,hFuel,hJ,hCal⟩ := hC
  have hRank (x z : Fin n) (hxz : x≠z) := by
    let S := p3PhysicalSeedPool n G x z
    have he (b : Fin n×Fin n) (hb : b∈S) (j : Fin 3) :
        pathSeedRoot z.val b.1.val b.2.val x.val j∈G.toFinset := by
      have h := (residual_simple_seed_membership_edges _ x z b).mp (mem_filter.mp hb).1
      fin_cases j
      · exact h.2.2.1.2
      · exact h.2.2.2.1.2
      · exact h.2.2.2.2.2
    let e (b : Fin n×Fin n) (hb : b∈S) (j : Fin 3) : HostEdge G := ⟨_,he b hb j⟩
    have hFoc (b : Fin n×Fin n) (hb : b∈S) : p3PhysicalFocus G x z b=(fun j=>{e b hb j}) := by
      funext j
      simp [p3PhysicalFocus,degreeGridFocus,he b hb j,e]
    have hh := p3_native_book_finite_ratio (os:=os) hw hND hCanon x z hxz 152 50 J R M (ell+1) M
      hSize hn0 hp hp1 hDp hD hShort hShort' (by norm_num) (by norm_num) (by norm_num)
      hM hM' le_rfl hJ hFuel hV hVR hB (hBaseDen x z hxz) (by
        intro b hb
        rw [hFoc b hb]
        exact (hCal (e b hb)).1) (by
        intro b hb
        rw [hFoc b hb]
        simpa only [Fintype.card_fin,err,q,D] using (hCal (e b hb)).2)
      hq.le hδ.le hδ3 hε0 hTol.2.2.2 (hMargin _ le_rfl)
    exact hh
  have hh := p3_suffix_actual_union n G q δ _ _ M R hB hDen hWinLo hWinHi hRank
  exact hh.trans (by simpa only [R,D,q,δ,neg_mul,neg_div] using hTail)

#print axioms native_p3_suffix_good_cut
end
end JSP960.TerminalDegreeAdaptive.ManySpines


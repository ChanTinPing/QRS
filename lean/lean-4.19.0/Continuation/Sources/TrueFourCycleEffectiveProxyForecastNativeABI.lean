module

public import TerminalDegreeLateEnergyThinSameMPrefixDensity
public import TrueFourCycleEffectiveProxyForecastJensen
public import TrueFourCycleEffectiveProxyForecastCenterPolynomial
public import TerminalEdgeMassNativeSuffixBiasEndpoint
public import TrueFourCyclePrefixSignedGradientNative
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- The root ordering in the earlier degree predictor and the
canonical ordering in the C4 matrix give the very same cavity tail. -/
theorem effective_proxy_forecast_canonical_rootPay
    (n : ℕ) (g : Graph) (base : Offer)
    (hLive : (liveProposals (physicalCompleteOffers n) g).Nonempty) (u v : ℕ) :
    let e := canonicalEdge u v
    degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) g =
      degreeGatePhysicalRootPay clockMeasure u v base (physicalCompleteOffers n) g := by
  classical
  intro e
  have hOrd : e.1≤e.2 := min_le_max
  have hE : canonicalEdge e.1 e.2 = e := by
    unfold canonicalEdge
    rw [min_eq_left hOrd,max_eq_right hOrd]
  by_cases he : e∈g
  · let T := liveProposals (physicalCompleteOffers n) g
    let hw : ∀ t∈T,Eligible g t := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let τ : CutFace T := ⟨hLive.choose,hLive.choose_spec⟩
    obtain ⟨K,hK⟩ := depthMap_exists_limit C
      (show 0≤(T.card:ℝ) by positivity)
      (fun a => by
        have H : (C.offers a).card ≤ T.card := by simpa using card_le_univ (C.offers a)
        exact_mod_cast H)
    change canonicalEdge u v∈g at he
    have he' : canonicalEdge e.1 e.2∈g := hE.symm ▸ he
    unfold degreeGatePhysicalRootPay
    rw [ite_eq_left he',ite_eq_left he]
    rw [degree_gate_cover_limit_is_paired_root e.1 e.2 base g T hw he' τ K hK,
      degree_gate_cover_limit_is_paired_root u v base g T hw he τ K hK]
    have hSame : (⟨canonicalEdge e.1 e.2,List.mem_toFinset.mpr he'⟩ : CutEdge g) =
        ⟨canonicalEdge u v,List.mem_toFinset.mpr he⟩ := Subtype.ext hE
    rw [hSame]
  · have he' : canonicalEdge e.1 e.2∉g := fun h=>he (hE ▸ h)
    unfold degreeGatePhysicalRootPay
    rw [ite_eq_right he',ite_eq_right he]

theorem effective_proxy_forecast_private_row_is_predictor
    (n : ℕ) (g : Graph) (base : Offer)
    (hLive : (liveProposals (physicalCompleteOffers n) g).Nonempty) (u : Fin n) :
    (∑ v,nativePrefixGradientField n g base u v)=
      lateDegreePredictor n g (lateDegreeRootPay n base g) u := by
  classical
  let A := lateDegreeHostRow n g u
  have hs (v : Fin n) : v∈A ↔ u≠v ∧ canonicalEdge u.val v.val∈g := by
    unfold A lateDegreeHostRow
    rw [degree_physical_site_iff]
    simp only [List.mem_toFinset]
    rfl
  unfold lateDegreePredictor
  change (∑ v,nativePrefixGradientField n g base u v)=∑ v∈A,lateDegreeRootPay n base g u v
  calc
    _ = ∑ v,if v∈A then lateDegreeRootPay n base g u v else 0 := by
      refine sum_congr rfl fun v _=> ?_
      by_cases h : v∈A
      · rw [ite_eq_left h]
        unfold nativePrefixGradientField lateDegreeRootPay
        rw [ite_eq_right ((hs v).mp h).1]
        exact effective_proxy_forecast_canonical_rootPay n g base hLive u.val v.val
      · rw [ite_eq_right h]
        by_cases huv : u=v
        · simp [nativePrefixGradientField,huv]
        have hNo : canonicalEdge u.val v.val∉g := fun H=>h ((hs v).mpr ⟨huv,H⟩)
        have hPay := effective_proxy_forecast_canonical_rootPay n g base hLive u.val v.val
        unfold nativePrefixGradientField
        rw [ite_eq_right huv,hPay]
        exact ite_eq_right hNo
    _ = _ := by
      rw [←sum_filter]
      apply sum_congr (by ext v; simp) (fun _ _=>rfl)

/-- Literal conditional forecast center for the accepted host. -/
def effectiveProxyForecastAtHost (n : ℕ) (g : Graph) : ℝ :=
  2*nativeTerminalEdgeMassMean n (physicalCompleteOffers n) g / ((n:ℝ)*((n:ℝ)-1))

theorem effective_proxy_forecast_rank_center (n : ℕ)
    (ξ : ActualRank (physicalCompleteOffers n)) :
    effectiveProxyForecastAtHost n (t4ActualPrefixHost n ξ) =
      nativeC4PrefixPredictedDensity n ξ := rfl

/-- Exact row energy decomposition. The mean bias term is STRICTLY
the established actual-suffix/private edge-mass bias, not edge L1. -/
theorem effective_proxy_native_forecast_row_energy_exact
    {n : ℕ} (hn : 2≤n) (g : Graph) (base : Offer)
    (hGeo : ∀ e∈g,e.1<e.2 ∧ e.2<n)
    (hLive : (liveProposals (physicalCompleteOffers n) g).Nonempty) :
    let A := nativePrefixGradientField n g base
    let Q := lateDegreePredictor n g (lateDegreeRootPay n base g)
    let q := effectiveProxyForecastAtHost n g
    (∑ u,(∑ v,signedCenter A q u v)^2)=
      terminalVectorEnergy Q+4/(n:ℝ)*(degreeGateNativeSuffixMeanBias n base g)^2 := by
  classical
  intro A Q q
  let N := (n:ℝ)
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hN : 2≤N := by unfold N; exact_mod_cast hn
  have h0 : N≠0 := by linarith
  have h1 : N-1≠0 := by linarith
  have hRow (u : Fin n) : (∑ v,signedCenter A q u v)=Q u-(N-1)*q := by
    rw [effective_proxy_forecast_center_row_shift A q 0 q]
    simp only [signedCenter,ite_self,sub_zero,Fintype.card_fin,zero_sub]
    rw [effective_proxy_forecast_private_row_is_predictor n g base hLive u]
    ring
  have hMass := degree_gate_edge_mass_predictor_handshake n g base hGeo hLive
  have hMean : terminalVectorMean Q-(N-1)*q =
      (2/N)*(degreeGateEdgeMassScore n base g-nativeTerminalEdgeMassMean n (physicalCompleteOffers n) g) := by
    have hf : (∑ u,Q u)=2*degreeGateEdgeMassScore n base g := by linarith only [hMass]
    unfold terminalVectorMean q effectiveProxyForecastAtHost
    rw [Fintype.card_fin,hf]
    let S := degreeGateEdgeMassScore n base g
    let M := nativeTerminalEdgeMassMean n (physicalCompleteOffers n) g
    change (2*S)/N-(N-1)*(2*M/(N*(N-1)))=(2/N)*(S-M)
    field_simp [h0,h1]
  simp only [hRow]
  rw [terminal_vector_energy_minimum Q ((N-1)*q),hMean]
  unfold degreeGateNativeSuffixMeanBias
  rw [sq_abs,Fintype.card_fin]
  unfold N
  field_simp [show (n:ℝ) ≠ 0 from h0]
  ring

end
end JSP960.TrueFourCycle

module

public import TerminalDegreeLateEnergyWedgeCompare
public import TerminalDegreeLateEnergyPortableWedgeRisk
public import TerminalDegreeLateEnergyPortableCatalogue
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog PathLayout Eager Replay PreparedCalibration PriorCompetition IntegerCut FuelChoice FirstMoment
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem late_degree_portable_wedge_compare {a η : ℝ} (ha : 0<a) (hη : 0<η)
    (hη1 : η≤1/2) (haη : a≤2*η) (j k : ℕ) (hj : 3≤2^(j+1))
    (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ))
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,∀ (G : Graph),
      let H := actualCut η n
      let D := wheelCutDensity n (n.choose 2:ℝ) H
      CompleteAcceptedAt n H G →
      (∀ e∈G.toFinset, |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-D|
        ≤(n:ℝ)^(-a)*D) →
      wheelGuard n H (2^(j+1)-3) (n.choose 2:ℝ) ((n:ℝ)^(-a/4)) H G →
      ∀ (base : Offer), (liveProposals (physicalCompleteOffers n) G).Nonempty →
      ∀ v y z,y∈lateDegreeHostRow n G v→z∈lateDegreeHostRow n G v→y≠z→
      let T := physicalCompleteOffers n
      let M y := prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w))
      let J := prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w ∧
        canonicalEdge v.val z.val∈suffixTerminal T G w))
      let Q := lateDegreeRootPay n base G v
      let R := lateDegreePortableWedgeRisk η q n G v y z
      |M y-Q y|≤R ∧ |M z-Q z|≤R ∧ |J-Q y*Q z|≤R := by
  filter_upwards [degree_late_arbitrary_cut_catalogue_min_fuel ha hη hη1 haη j k hj hSize hk, eventually_ge_atTop (12:ℕ)] with n hCal hn
  intro G H D hq' hRow hWheel base hLive v y z hy hz hne
  dsimp only
  let T := physicalCompleteOffers n
  let F := lateDegreeWedgeSeed v y z
  let U := univ.image (lateDegreeWedgeLabels v y z)
  let R := {e // e∈F}
  let d := t4Depth q n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let B := ⌊2*D⌋₊
  have hyG := (degree_physical_site_iff G v y).mp hy |>.2
  have hzG := (degree_physical_site_iff G v z).mp hz |>.2
  have hyF : canonicalEdge v.val y.val∈F := by simp [F,lateDegreeWedgeSeed]
  have hzF : canonicalEdge v.val z.val∈F := by simp [F,lateDegreeWedgeSeed]
  have hF : F⊆G.toFinset := by
    intro e he
    simp only [F,lateDegreeWedgeSeed,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact hyG
    · exact hzG
  let r : R := ⟨_,hyF⟩
  let s : R := ⟨_,hzF⟩
  let : Nonempty R := ⟨r⟩
  have hrs : r≠s := fun h=>late_degree_wedge_edge_ne v y z hne (congrArg Subtype.val h)
  have hFCard : F.card=2 := late_degree_wedge_card v y z hne
  have hFree (t : Offer) : ¬faceEdges t⊆F := by
    intro h
    have hh := card_le_card h
    rw [faceEdges_card,hFCard] at hh
    omega
  let e (u : R) : CutEdge G := ⟨u.val,hF u.property⟩
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hq'
  have hSort (u : Edge) (hu : u∈F) : u.1<u.2 := (hGeo u (List.mem_toFinset.mp (hF hu))).1
  have hNE : os.toFinset=liveProposals T G := by simp [os,suffixCatalog]
  have hVert : ∀ t∈os,∀ x∈faceVerts t,x<n := by
    intro t ht x hx
    have hm : t∈liveProposals T G := hNE ▸ List.mem_toFinset.mpr ht
    exact Finset.mem_range.mp ((mem_physicalCompleteOffers.mp (Finset.mem_filter.mp hm).1) hx)
  let τ : CutFace os.toFinset := ⟨hLive.choose,hNE.symm ▸ hLive.choose_spec⟩
  have hCo := integer_cut_polynomial_corridor hη.le hη1 hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hD : 0<D := (Real.rpow_pos_of_pos hn0 _).trans_le hCo.2.2.1
  have hd : 0<d := t4Depth_pos q hq (by omega)
  let E (m : ℕ) := (B:ℝ)*depthEnvelope (B:ℝ) m
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,mul_zero] using (depthEnvelope_tendsto_zero (show (0:ℝ)≤B by positivity)).const_mul (B:ℝ)
  apply late_degree_joint_abs_limit _ _ _ _ _ _ E hE
  intro m
  obtain ⟨hRows,fuel,hm,hf,hdf,hSite⟩ := hCal G hq' hRow hWheel R d m hd
  let P (u : R) := (callMass (rootCall (L:=fuel) (os:=os) u {e u}) (fuel+1) 1).toReal
  have hApp (w : Fin n) (hwF : canonicalEdge v.val w.val∈F) :
      |P ⟨_,hwF⟩-lateDegreeRootPay n base G v w|≤E (fuel+1) := by
    have h := degree_gate_canonical_callMass_approximates_rootPay (L:=fuel) T hNE
      v.val w.val base (List.mem_toFinset.mp (hF hwF)) τ (⟨_,hwF⟩:R) (fuel+1)
      (Or.inr (by omega)) (B:ℝ) (by positivity)
      (fun u=>by exact_mod_cast hRows u)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hRows ⟨_,hF hwF⟩
  refine ⟨fuel+1,hm,P r,P s,hApp y hyF,hApp z hzF,?_⟩
  simp only [lateDegreePortableWedgeRisk, ite_eq_right hne, lateDegreePortableTemplateRisk]
  exact degree_late_host_pair_marginal_abs T G F hF (by omega) hND U _ rfl hSort
    (late_degree_wedge_label_cover v y z) hFree d n B D hD hVert hRows fuel hf hdf
    (hSite e).1 r s hrs

#print axioms late_degree_portable_wedge_compare
end
end JSP960.TerminalDegreeAdaptive

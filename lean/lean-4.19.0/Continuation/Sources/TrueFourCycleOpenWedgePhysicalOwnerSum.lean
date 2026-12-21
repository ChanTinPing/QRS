module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExactCovariance
public import TrueFourCycleOpenWedgeDirtyCover
@[expose] public section

/-! Endpoints of the exact local comparison: the left side is a real
two-root covariance; the right side uses fixed finite oriented-core
owners on the common physical raw tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 23000000 in
theorem actual_open_wedge_covariance_to_capped_owner_sum
    {g : Graph} {os : List Offer} {B m : ℕ}
    (T : Offer) (v a c : ℕ) (hvA : v≠a) (hvC : v≠c) (haC : a≠c) (hT : faceVerts T={v,a,c})
    (hNo : edge a c∉g.toFinset) (hg : g.Nodup) (hos : os.Nodup)
    (hi : ∀ U∈os,Eligible (edge a c::g) U)
    (hLiveOriginal : ∀ U∈os,Eligible g U)
    (ban : Finset Offer) (phys : OfferType os≃Fin m) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (hCanon : ∀ e∈(edge a c::g).toFinset,e.1<e.2)
    (hBound : ∀ e∈(edge a c::g).toFinset,e.2<n)
    (hPool : ∀ U : Offer,faceEdges U⊆(edge a c::g).toFinset→edge a c∉faceEdges U→U∈os)
    (hSeed : faceEdges T⊆within (faceVerts T) (edge a c::g).toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (seedTag : Fin 3→SeedTag (faceEdges T)) (hTag : ∀ j : Fin 3,j≠0→seedTag 0≠seedTag j)
    (e : Fin 3→HostEdge (edge a c::g)) (he : ∀ j,(e j).val=(seedTag j).val)
    (he₀ : (e 0).val=edge v a) (he₁ : (e 1).val=edge v c) (he₂ : (e 2).val=edge a c)
    (t : Fin 3→ℝ) (ht : ∀ j,t j≤1)
    (dirty : OfferType os→Set (RealKeys os Bool→ℝ)) :
    let r (j : Fin 3) : Call Unit (edge a c::g) os B := nativeTerminalRoot B (e j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let raw : Set (RealKeys os Bool→ℝ) := {x | seedSixRaw os q (nativeFin2Tape x)}
    (∀ p x,x∈raw→x∉openWedgeRawSmall hi (faceEdges T) (faceVerts T) phys p q r t→
      literalNativeRawSixMark phys p q r t x≠0→x∈dirty p) →
    |rootCov clockMeasure (physicalRootFunction phys.symm g (edge v a) (t 0))
        (physicalRootFunction phys.symm g (edge v c) (t 1)) -
      (1/2:ℝ)*(∑ F∈nativeOpenWedgeOwnerRoster n q,∑ p : OfferType os,
        ∫ x,nativeOpenWedgeCellRawScore hi T v (edge v a) (edge a c) F phys p q r t x ∂ν)|≤
      (1/2:ℝ)*∑ p : OfferType os,((ν (rawᶜ∪dirty p)).toReal+(ν rawᶜ).toReal) := by
  classical
  intro r ν raw hCover
  let G := edge a c::g
  have hG : G.Nodup := List.nodup_cons.mpr ⟨fun h=>hNo (List.mem_toFinset.mpr h),hg⟩
  have hUnused (U : Offer) (hU : U∈os.toFinset) : edge a c∉U.edges :=
    fun h=>hNo (List.mem_toFinset.mpr (eligible_iff_edges.mp (hLiveOriginal U (List.mem_toFinset.mp hU)) _ h))
  have hUnused' (U : Offer) (hU : U∈os) : edge a c∉faceEdges U :=
    fun h=>hUnused U (List.mem_toFinset.mpr hU) (mem_faceEdges.mp h)
  have hHost (U : Offer) (hU : U∈os) : faceEdges U⊆G.toFinset :=
    fun z hz=>List.mem_toFinset.mpr (eligible_iff_edges.mp (hi U hU) z (mem_faceEdges.mp hz))
  have hFocus (j : Fin 3) : (physicalCall (r j)).focus={(seedTag j).val} :=
    (nativeTerminalRoot_focus B (e j)).trans (congrArg (fun z=>({z} : Finset Edge)) (he j))
  have hScope (j : Fin 3) : coversFocus (faceVerts T) (physicalCall (r j)).focus := by
    rw [hFocus]
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact face_edge_endpoints (seedTag j).property
  have hA : edge v a≠edge a c := by
    intro hh
    rcases edge_eq_iff.mp hh with h|h <;> tauto
  have hC : edge v c≠edge a c := by
    intro hh
    rcases edge_eq_iff.mp hh with h|h <;> tauto
  let F (j : Fin 3) := physicalRootFunction phys.symm G (e j).val (t j)
  let s (p : OfferType os) (x : RealKeys os Bool→ℝ) :=
    activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm (nativeFin2Tape x))
  let k (p : OfferType os) := (openWedgeRawSmall hi (faceEdges T) (faceVerts T) phys p q r t).indicator
    (literalNativeRawSixMark phys p q r t)
  have hPart := literal_native_open_wedge_capped_six_integral_is_owned_cells hi T v a c
    hvA hvC haC hT hUnused' ban phys q n hB hQ r t hHost hCanon hBound hPool hSeed hEnabled
    seedTag hTag hFocus hScope e (fun _=>()) (fun _=>rfl) he₀ he₁ he₂
  have hPoint (p : OfferType os) (x : RealKeys os Bool→ℝ) : k p x=
      signedEventCut ((extraSnapshot (actualPresentation Unit G os B hi) (faceEdges T) (faceVerts T)
        (mixedTrace (actualPresentation Unit G os B hi) q (List.ofFn (trueRawSixJob phys p r t x)))).card≤1)
        (literalNativeRawSixMark phys p q r t x) := by
    let event := openWedgeRawSmall hi (faceEdges T) (faceVerts T) phys p q r t
    by_cases h : x∈event
    · exact (Set.indicator_of_mem h _).trans (signedEventCut_true h _).symm
    · exact (Set.indicator_of_not_mem h _).trans (signedEventCut_false h _).symm
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hIK (p : OfferType os) : Integrable (k p) ν :=
    (integrate_bounded_real ν (literal_native_raw_six_mark_measurable phys p q r t) 1
      (literal_native_raw_six_mark_abs_one phys p q r t)).indicator
      (measurable_open_wedge_raw_small hi (faceEdges T) (faceVerts T) phys p q r t)
  have hJ := integral_finset_sum (Finset.univ : Finset (OfferType os)) (fun p _=>hIK p)
  simp_rw [hPoint] at hJ
  rw [hPart] at hJ
  let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let z := nativeFin2TapeEquiv os
  have hZ : MeasurePreserving z ν μ :=
    measurePreserving_piCongrLeft (fun _ : OfferType os×Fin 2=>clockMeasure)
      ((Equiv.refl (OfferType os)).prodCongr finTwoEquiv.symm)
  have hCov := root_cov_eq_physical_passive_dummy_braces phys.symm g (edge v a) (edge v c)
    (edge a c) hA hC hUnused (t 0) (t 1) (t 2)
  dsimp only at hCov
  rw [hCov,hJ]
  simp_rw [←hPoint]
  have hv₀ : F 0=physicalRootFunction phys.symm G (edge v a) (t 0) := by simp [F,he₀]
  have hv₁ : F 1=physicalRootFunction phys.symm G (edge v c) (t 1) := by simp [F,he₁]
  have hv₂ : F 2=physicalRootFunction phys.symm G (edge a c) (t 2) := by simp [F,he₂]
  have hMean (i : Fin m) : (∫ x,
      activePassiveBrace i (physicalRootFunction phys.symm G (edge v a) (t 0))
      (physicalRootFunction phys.symm G (edge v c) (t 1))
      (physicalRootFunction phys.symm G (edge a c) (t 2)) (braceTape phys.symm x) ∂μ)=
      ∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape phys.symm (nativeFin2Tape x)) ∂ν := by
    rw [←hv₀,←hv₁,←hv₂]
    rw [show nativeFin2Tape (os:=os) = ⇑z from (funext (nativeFin2TapeEquiv_apply os)).symm]
    exact (hZ.integral_comp z.measurableEmbedding
      (fun x=>activePassiveBrace i (F 0) (F 1) (F 2) (braceTape phys.symm x))).symm
  change |(1/2:ℝ)*(∑ i : Fin m,∫ x,
      activePassiveBrace i (physicalRootFunction phys.symm G (edge v a) (t 0))
      (physicalRootFunction phys.symm G (edge v c) (t 1))
      (physicalRootFunction phys.symm G (edge a c) (t 2)) (braceTape phys.symm x) ∂μ)-
    (1/2:ℝ)*(∑ p : OfferType os,∫ x,k p x ∂ν)|≤_
  simp_rw [hMean]
  rw [←(Equiv.sum_comp phys (fun i : Fin m=>∫ x,
    activePassiveBrace i (F 0) (F 1) (F 2) (braceTape phys.symm (nativeFin2Tape x)) ∂ν))]
  rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _=>?_ )
  exact actual_open_wedge_raw_capped_discard (B:=B) hi hG hos (faceEdges T) (faceVerts T) phys p q e t ht
    (dirty p) (hCover p)

end
end JSP960.TrueFourCycle

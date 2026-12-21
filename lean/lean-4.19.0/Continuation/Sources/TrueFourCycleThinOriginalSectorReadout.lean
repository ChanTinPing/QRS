module

public import TrueFourCycleThinOriginalClassification
public import TrueFourCycleIndependentOffShortSoleAliasActualOldRerootExposure
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartPrefix
public import TrueFourCycleLongInjectiveNativeMiddleCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem ordered_exposure_endpoints_eq_iff (e f : Edge)
    (he : e.1≤e.2) (hf : f.1≤f.2) :
    offExposeEndpoints e=offExposeEndpoints f ↔ e=f := by
  constructor
  · intro h
    have hE₁ : e.1=f.1 ∨ e.1=f.2 := by
      have H : e.1∈offExposeEndpoints f := h ▸ (by simp [offExposeEndpoints])
      simpa [offExposeEndpoints] using H
    have hE₂ : e.2=f.1 ∨ e.2=f.2 := by
      have H : e.2∈offExposeEndpoints f := h ▸ (by simp [offExposeEndpoints])
      simpa [offExposeEndpoints] using H
    have hF₁ : f.1=e.1 ∨ f.1=e.2 := by
      have H : f.1∈offExposeEndpoints e := h.symm ▸ (by simp [offExposeEndpoints])
      simpa [offExposeEndpoints] using H
    have hF₂ : f.2=e.1 ∨ f.2=e.2 := by
      have H : f.2∈offExposeEndpoints e := h.symm ▸ (by simp [offExposeEndpoints])
      simpa [offExposeEndpoints] using H
    exact Prod.ext (by omega) (by omega)
  · exact congrArg offExposeEndpoints

theorem off_thin_native_lift_focus_eq
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) (hz : z.1.1≤z.1.2) :
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    (offExposeEndpoints (degreeGateBirthParent J.t)).image S.φ =
      (offExposeEndpoints (degreeGateBirthParent J.u)).image S.φ ↔
      degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2 := by
  intro S
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have hRoot : degreeGatePaintEdge S.φ (0,1)=z.1 := by
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    change S.φ 0=z.1.1 at h0
    change S.φ 1=z.1.2 at h1
    change canonicalEdge (S.φ 0) (S.φ 1)=z.1
    rw [h0,h1]
    exact Prod.ext (min_eq_left hz) (max_eq_right hz)
  have hW : degreeGateResourceAddress S hs (degreeGateBirthParent J.t) (S.live J.t J.ht).1 =
      z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress S hs (degreeGateBirthParent J.u) (S.live J.u J.hu).1 =
      z.2.1.2 := congrArg Prod.fst J.addrRight
  have hl := off_short_old_actual_exposure_image S hs (degreeGateBirthParent J.t) (S.live J.t J.ht).1
  have hr := off_short_old_actual_exposure_image S hs (degreeGateBirthParent J.u) (S.live J.u J.hu).1
  rw [hRoot,hW] at hl
  rw [hRoot,hV] at hr
  rw [hl,hr]
  apply ordered_exposure_endpoints_eq_iff
  · have H := degree_gate_address_current S hs (degreeGateBirthParent J.t) (S.live J.t J.ht).1
    rw [hRoot,hW] at H
    rw [H]
    exact min_le_max
  · have H := degree_gate_address_current S hs (degreeGateBirthParent J.u) (S.live J.u J.hu).1
    rw [hRoot,hV] at H
    rw [H]
    exact min_le_max

theorem off_thin_native_mark_sector_readout_at
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) (hz : z.1.1≤z.1.2) (cutoff : ℕ) :
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let A := offExposeEndpoints (degreeGateBirthParent J.t)
    let B := offExposeEndpoints (degreeGateBirthParent J.u)
    let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
    let k := longInjectiveCommonCount z
    let a := z.2.1.1.length-k
    let b := z.2.1.2.length-k
    J.sector J.third k cutoff=
      offSecondSector (decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2))
        (decide (∃ x,x∈A ∧ x∈B))
        (decide (degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2))
        (decide (J.third∈U.image S.φ)) (U.card-(U.image S.φ).card)
        (a+b) cutoff := by
  intro S hs A B U k a b
  have hN : offNativeNested S hs J.t J.u J.ht J.hu =
      decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2) := by
    have H := off_thin_selected_lift_nonnested_iff J
    change offNativeNested S hs J.t J.u J.ht J.hu=false ↔ _ at H
    by_cases h : offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2
    · simp [h,H.mpr h]
    · simp [h,Bool.eq_true_of_not_eq_false (fun hf=>h (H.mp hf))]
  have hAB : (A∩B).Nonempty ↔ ∃ x,x∈A ∧ x∈B := by
    simp only [Finset.Nonempty,Finset.mem_inter]
  have hFocus : A.image S.φ=B.image S.φ ↔
      degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2 :=
    off_thin_native_lift_focus_eq J hz
  have hL := degree_gate_chart_word_length S hs (S.roster.image S.physical)
    (fun t ht=>mem_image_of_mem _ ht) (degreeGateBirthParent J.t) (S.live J.t J.ht).1
  have hR := degree_gate_chart_word_length S hs (S.roster.image S.physical)
    (fun t ht=>mem_image_of_mem _ ht) (degreeGateBirthParent J.u) (S.live J.u J.hu).1
  change (degreeGateOfferAddress S hs J.t J.ht).1.length=_ at hL
  change (degreeGateOfferAddress S hs J.u J.hu).1.length=_ at hR
  rw [J.addrLeft] at hL
  rw [J.addrRight] at hR
  unfold OffNativeOrderedMarkLift.sector offOriginalMarkedSector offNativeExposureSector
  change offSecondSector (offNativeNested S hs J.t J.u J.ht J.hu) (decide ((A∩B).Nonempty))
    (decide (A.image S.φ=B.image S.φ)) (decide (J.third∈U.image S.φ))
    (U.card-(U.image S.φ).card) _ _ = _
  have hShared : decide ((A∩B).Nonempty)=decide (∃ x,x∈A ∧ x∈B) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hAB
  have hSame : decide (A.image S.φ=B.image S.φ)=
      decide (degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hFocus
  rw [hN,hShared,hSame,←hL,←hR]

theorem off_thin_native_mark_sector_readout
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) (hz : z.1.1≤z.1.2) (L : ℕ) :
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let A := offExposeEndpoints (degreeGateBirthParent J.t)
    let B := offExposeEndpoints (degreeGateBirthParent J.u)
    let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
    let k := longInjectiveCommonCount z
    let a := z.2.1.1.length-k
    let b := z.2.1.2.length-k
    J.sector J.third k (offThinRectangleCutoff L z)=
      offSecondSector (decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2))
        (decide (∃ x,x∈A ∧ x∈B))
        (decide (degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2))
        (decide (J.third∈U.image S.φ)) (U.card-(U.image S.φ).card)
        (a+b) (if a≤L ∧ b≤L then a+b+1 else 0) :=
  off_thin_native_mark_sector_readout_at J hz (offThinRectangleCutoff L z)

theorem off_thin_native_selected_sector_at_coordinates
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d l r k G)
    (hc : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    offNativeSelectedMarkedSector N d l r k cutoff G base ⟨z,h⟩ =
      offNativeSelectedMarkedSector N d z.2.1.1.length z.2.1.2.length
        (longInjectiveCommonCount z) cutoff G base ⟨z,hc⟩ := by
  obtain ⟨_,_,hl,hr,hk⟩ := longInjective_native_sector_unpack N d l r k G z h
  have hK : longInjectiveCommonCount z=k := longInjective_common_count_unique _ _ hk
  subst l
  subst r
  subst k
  rfl

#print axioms off_thin_native_lift_focus_eq
#print axioms off_thin_native_mark_sector_readout
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

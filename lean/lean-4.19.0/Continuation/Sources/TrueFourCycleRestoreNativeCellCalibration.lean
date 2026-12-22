module

public import TrueFourCycleRestoreActiveNamedMarks
public import TrueFourCycleRestorePhysicalHomogeneousChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM
open scoped Topology Classical BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Exact shape-facing application of the two-sided private singleton
    law to the packed cell chosen on the original rank. The two masks
    are not changed by reassigning timings. -/
theorem restore_native_packet_homogeneous_comparison {n J B j : ℕ}
    (v : HigherOffTuple n) (G : Graph) (hG : ∀ e∈G.toFinset,e.2<n)
    (hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (hAbs : edge v.2.1.val v.2.2.2.val∉G)
    (hActive : ∃ S∈suffixCatalog (physicalCompleteOffers n) G,
      nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 S=true)
    (es : Fin J↪HostEdge G)
    (hFull : ∀ e : HostEdge G,e.val∈restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2↔∃ i,es i=e)
    (T U : Offer) (hT : faceVerts T={v.1.val,v.2.1.val,v.2.2.1.val})
    (hU : faceVerts U={v.1.val,v.2.2.1.val,v.2.2.2.val})
    (hD : 0<lowerCommonD n) (ε : ℝ) (hε : ε∈Set.Icc (0:ℝ) (1/10))
    (hb : nativePrefixMeanDensity n G∈Set.Icc (0:ℝ) 1)
    (hbQ : nativePrefixMeanDensity n G≤2*benchmark (lowerCommonD n) 1)
    (hLife : ∀ (e : HostEdge G) (t : ℝ),t∈Set.Icc (0:ℝ) 1 →
      let os := suffixCatalog (physicalCompleteOffers n) G
      |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B)
        (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) j e) t-benchmark (lowerCommonD n) t|≤
        ε*benchmark (lowerCommonD n) t) :
    let os := suffixCatalog (physicalCompleteOffers n) G
    let W := (Measure.pi fun _ : RestoreNamed (nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2) os=>clockMeasure).prod
      (Measure.pi fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=B)
        (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) j (es i))
    let l := Finset.univ.filter (fun i=>nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i∈G)
    let b := nativePrefixMeanDensity n G
    |(∫ x,restorePackedIndependentScore v (physicalCompleteOffers n) G es T U b x ∂W)-
      restoreHomogeneousAxisTerm n G v.1 v.2.1 v.2.2.1 v.2.2.2| ≤
      12000*ε*b^(4-l.card)*(benchmark (lowerCommonD n) 1)^l.card*(Real.sqrt (lowerCommonD n))⁻¹+
      (if T∈os ∧ U∈os then 4*b else 0) := by
  intro os W l b
  let D := lowerCommonD n
  let off := nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2
  let μ := Measure.pi (fun _ : RestoreNamed off os=>clockMeasure)
  let ν (i : Fin J) := nativeEffectivePortLifeLaw (os:=os) (B:=B)
    (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) j (es i)
  let u (z : RestoreNamed off os→ℝ) := restoreNamedMark z T
  let w (z : RestoreNamed off os→ℝ) := restoreNamedMark z U
  let onL := decide (T∈os)
  let onR := decide (U∈os)
  obtain ⟨inc,_,hProject⟩ := restore_real_five_port_pushforward v G hd es hFull ν
  let live := restoreLiveFive v G
  let τ := restoreSparseLaw live inc ν
  let (i : RestorePorts) : IsProbabilityMeasure (τ i) := restore_sparse_law_probabilities live inc ν i
  have hL (i : Fin 4) : Sum.inl i∈live ↔ i∈l := by simp [live,restoreLiveFive,restoreFiveResource,l]
  have hChord : (.inr () : RestorePorts)∈live := by
    obtain ⟨S,hSm,hS⟩ := hActive
    exact (restore_internal_live_forces_chord _ _ _ _ G S hS
      (c4_suffix_catalog_eligible _ _ _ hSm)).resolve_right hAbs
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have hLflag := restore_left_face_flag _ _ _ G hG hab hac hbc T hT
  have hRflag := restore_right_face_flag _ _ _ G hG hac had hcd U hU
  have hKL : onL=true → restoreLeftPair⊆l := by
    intro h i hi
    have hF := hLflag.mp (of_decide_eq_true h)
    simp only [restoreLeftPair,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.2.1⟩
  have hKR : onR=true → restoreRightPair⊆l := by
    intro h i hi
    have hF := hRflag.mp (of_decide_eq_true h)
    simp only [restoreRightPair,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.2.1⟩
  have hIT : off T=true := by
    apply decide_eq_true
    rw [hT]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp
  have hIU : off U=true := by
    apply decide_eq_true
    rw [hU]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp
  have hTU : T≠U := by
    intro he
    have hh : v.2.1.val∈faceVerts U := by rw [←he,hT]; simp
    rw [hU] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hab (Fin.ext h.symm)
    · exact hbc (Fin.ext h)
    · exact hbd (Fin.ext h)
  have hUmp : onL=true → MeasurePreserving u μ clockMeasure := fun h=>
    restore_named_mark_actual_active os T (of_decide_eq_true h) hIT
  have hWmp : onR=true → MeasurePreserving w μ clockMeasure := fun h=>
    restore_named_mark_actual_active os U (of_decide_eq_true h) hIU
  have hPair : onL && onR → MeasurePreserving (fun z=>(u z,w z)) μ (clockMeasure.prod clockMeasure) := by
    intro h
    obtain ⟨h₁,h₂⟩ : onL = true ∧ onR = true := by simpa only [Bool.and_eq_true] using h
    exact restore_named_mark_actual_pair os T U (of_decide_eq_true h₁) (of_decide_eq_true h₂) hIT hIU hTU
  have hNa : ∀ᵐ z : RestoreNamed off os→ℝ ∂μ,u z∈Set.Icc (0:ℝ) 1 ∧ w z∈Set.Icc (0:ℝ) 1 :=
    (restore_named_mark_actual_time_box os T).and (restore_named_mark_actual_time_box os U)
  have hMissing : ∀ᵐ z : RestorePorts→ℝ ∂(Measure.pi τ),∀ i∉l,z (.inl i)=0 := by
    filter_upwards [restore_sparse_law_missing_ae live inc ν] with z hz
    exact fun i hi=>hz (.inl i) (fun h=>(hi ((hL i).mp h)))
  have hNull : ∀ i∉l,∀ t∈Set.Icc (0:ℝ) 1,offLifetimeTail (τ (.inl i)) t=0 :=
    fun i hi t ht=>restore_sparse_off_lifetime_tail_zero live inc ν _ (fun h=>hi ((hL i).mp h)) t ht.1
  have hRel : ∀ i,∀ t∈Set.Icc (0:ℝ) 1,((∃ a∈l,i=.inl a) ∨ i=.inr ()) →
      |offLifetimeTail (τ i) t-benchmark D t|≤ε*benchmark D t := by
    intro i t ht hs
    have hi : i∈live := by
      rcases hs with ⟨a,ha,rfl⟩|rfl
      · exact (hL a).mpr ha
      · exact hChord
    simpa only [τ,restoreSparseLaw,dite_eq_left hi,ν,D] using hLife (es (inc ⟨i,hi⟩)) t ht
  let P (z : (RestoreNamed off os→ℝ)×(RestorePorts→ℝ)) :=
    restorePackedRimScore b (fun i=>decide (i∈l)) (fun i=>z.2 (.inl i)) (z.2 (.inr ()))
      (u z.1) (w z.1) onL onR
  let pack (z : (RestoreNamed off os→ℝ)×(Fin J→ℝ)) :=
    (z.1,fun i : RestorePorts=>restorePhysicalPrivateLife es z.2 (restoreFiveResource v i))
  have hPack : MeasurePreserving pack W (μ.prod (Measure.pi τ)) :=
    (MeasurePreserving.id μ).prod hProject
  have hRead : restorePackedIndependentScore v (physicalCompleteOffers n) G es T U b=P∘pack := by
    funext z
    have hL' : (fun i=>decide (nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i∈G))=
        fun i=>decide (i∈l) := by funext i; apply Bool.decide_congr; simp [l]
    simp only [restorePackedIndependentScore,Function.comp_apply,P,pack,restoreFiveResource,
      u,w,onL,onR,hL']
    rfl
  have hPm : Measurable P :=
    restore_packed_score_measurable b (fun i=>decide (i∈l))
      (fun i (z : (RestoreNamed off os → ℝ) × (RestorePorts → ℝ)) => z.2 (.inl i))
      (fun (z : (RestoreNamed off os → ℝ) × (RestorePorts → ℝ)) => z.2 (.inr ()))
      (u∘Prod.fst) (w∘Prod.fst) onL onR
      (fun _=>(measurable_pi_apply _).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_snd)
      ((restore_named_mark_measurable T).comp measurable_fst)
      ((restore_named_mark_measurable U).comp measurable_fst)
  have hI : (∫ x,restorePackedIndependentScore v (physicalCompleteOffers n) G es T U b x ∂W)=
      ∫ z,P z ∂μ.prod (Measure.pi τ) := by
    rw [hRead,←hPack.map_eq]
    exact (integral_map_of_stronglyMeasurable hPack.measurable hPm.stronglyMeasurable).symm
  rw [hI,restore_homo_axis_literal_mark_average_chart _ _ _ _ G hG ⟨hab,hac,had,hbc,hbd,hcd⟩ hD T U hT hU]
  have h := restore_packed_mark_averaged_calibration μ τ u w (restore_named_mark_measurable T)
    (restore_named_mark_measurable U) hNa l D b ε hD hb hbQ hε onL onR hUmp hWmp hPair
    hKL hKR hMissing hNull hRel
  dsimp only at h
  simpa only [P,onL,onR,decide_eq_true_eq,Bool.and_eq_true] using h

end
end JSP960.TrueFourCycle

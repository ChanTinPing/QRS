module

public import TrueFourCycleDirectLiteralRimMeans
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def directSeedLive {n : ℕ} (v : DirectFourLabels n) (S : Finset Edge) (j : Fin 4) : Bool :=
  decide (labelledOrdinaryRimEdge v.val j∈S)

def directSeedHasFace {n : ℕ} (v : DirectFourLabels n) (S : Finset Edge) : Prop :=
  ∃ T : Offer,faceVerts T⊆directNamedRoots v ∧ T.edges.toFinset⊆S

theorem direct_rim_edges_injective {n : ℕ} (v : DirectFourLabels n) :
    Function.Injective (labelledOrdinaryRimEdge v.val) := by
  intro i j h
  rcases edge_eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact v.property (Fin.val_injective h₁)
  · have h₁ := v.property (Fin.val_injective h₁)
    have h₂ := v.property (Fin.val_injective h₂)
    exact ((by decide : ∀ i j : Fin 4, i=j+1→i+1=j→False) i j h₁ h₂).elim

theorem direct_seed_live_count (live : Fin 4→Bool) :
    (Finset.univ.filter fun j=>live j=false).card=4-liveRimCount live := by
  classical
  let A := (Finset.univ : Finset (Fin 4)).filter fun j=>live j=false
  let B := (Finset.univ : Finset (Fin 4)).filter fun j=>live j=true
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have hf := (Finset.mem_filter.mp ha).2
    have ht := (Finset.mem_filter.mp hb).2
    simp [hf] at ht
  have hU : A∪B=Finset.univ := by
    ext j
    cases h : live j <;> simp [A,B,h]
  have hC := Finset.card_union_of_disjoint hD
  rw [hU] at hC
  have hh : A.card+B.card=4 := by simpa using hC.symm
  change A.card=4-B.card
  omega

theorem direct_exact_seed_events {n : ℕ} (v : DirectFourLabels n) (S : Finset Edge)
    (h : PrefixTrace (lowerCommonSteps n))
    (hS : within (directNamedRoots v) (host (physicalCompleteGraph n) h).toFinset=S) :
    directActualLiveRims n v h=directSeedLive v S ∧
      (directActualHasFace n v h↔directSeedHasFace v S) := by
  classical
  let V := directNamedRoots v
  let g := host (physicalCompleteGraph n) h
  refine ⟨?_,?_⟩
  · funext j
    have hE : labelledOrdinaryRimEdge v.val j=edge (rotatedRoot v j 0) (rotatedRoot v j 1) := by
      simp [labelledOrdinaryRimEdge,rotatedRoot]
    have hEnds : (labelledOrdinaryRimEdge v.val j).1∈V ∧
        (labelledOrdinaryRimEdge v.val j).2∈V := by
      let a := rotatedRoot v j 0
      let b := rotatedRoot v j 1
      have hs : ({(edge a b).1,(edge a b).2}:Finset ℕ)={a,b} := direct_edge_endpoint_set _ _
      have hV : V = _ := direct_rotated_roots v j
      have hA : a∈V := by rw [hV]; simp [a]
      have hB : b∈V := by rw [hV]; simp [b]
      have hw : ({(edge a b).1,(edge a b).2}:Finset ℕ)⊆V := by
        rw [hs]
        intro x hx
        rcases (show x=a∨x=b by simpa using hx) with rfl|rfl <;> assumption
      rw [hE]
      change (edge a b).1 ∈ V ∧ (edge a b).2 ∈ V
      exact ⟨hw (by simp),hw (by simp)⟩
    simp only [V] at hEnds
    simp [directActualLiveRims,directSeedLive,←hS,within,hEnds.1,hEnds.2]
  · constructor
    · rintro ⟨T,hT,hV⟩
      exact ⟨T,hV,hS ▸ native_pivot_faceEdges_within g T V
        (c4_suffix_catalog_eligible _ _ T hT) hV⟩
    · rintro ⟨T,hV,hT⟩
      have hElig : Eligible g T := by
        apply eligible_iff_edges.mpr
        intro e he
        have H := hT (List.mem_toFinset.mpr he)
        rw [←hS] at H
        exact List.mem_toFinset.mp (Finset.mem_filter.mp H).1
      have hComp : T∈physicalCompleteOffers n := mem_physicalCompleteOffers.mpr
        (hV.trans (direct_named_roots_in_range v))
      have hIn : T∈suffixCatalog (physicalCompleteOffers n) g := by
        change T∈(liveProposals _ _).toList
        exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hComp,hElig⟩)
      exact ⟨T,hIn,hV⟩

theorem direct_seed_has_chord {n : ℕ} (v : DirectFourLabels n) (S : Finset Edge)
    (_hS : S⊆tetraNamedSeed (directNamedRoots v))
    (hF : directSeedHasFace v S) :
    3≤S.card ∧ liveRimCount (directSeedLive v S)+1≤S.card := by
  classical
  obtain ⟨T,hV,hE⟩ := hF
  have h3 := Finset.card_le_card hE
  change (faceEdges T).card≤S.card at h3
  rw [faceEdges_card] at h3
  let R := labelledLiveRimEdges v.val (directSeedLive v S)
  have hR : R⊆S := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact of_decide_eq_true (Finset.mem_filter.mp hj).2
  have hRC : R.card=liveRimCount (directSeedLive v S) := by
    unfold R labelledLiveRimEdges liveRimCount
    rw [Finset.card_image_of_injective _ (direct_rim_edges_injective v)]
  let a := (v.val 0).val
  let b := (v.val 1).val
  let c := (v.val 2).val
  let d := (v.val 3).val
  have hn (i j : Fin 4) (hh : i≠j) : (v.val i).val≠(v.val j).val :=
    fun he=>hh (v.property (Fin.val_injective he))
  have hab : a≠b := hn 0 1 (by decide)
  have hac : a≠c := hn 0 2 (by decide)
  have had : a≠d := hn 0 3 (by decide)
  have hbc : b≠c := hn 1 2 (by decide)
  have hbd : b≠d := hn 1 3 (by decide)
  have hcd : c≠d := hn 2 3 (by decide)
  obtain ⟨F⟩ := direct_ordinary_four_faces a b c d hab hac had hbc hbd hcd
  have hV' : directNamedRoots v=({a,b,c,d}:Finset ℕ) := by
    simpa [a,b,c,d,rotatedRoot] using direct_rotated_roots v 0
  have hChA : edge a c∉physicalOrdinaryRim a b c d := by
    simp [physicalOrdinaryRim,edge_eq_iff,hab,hac,had,hbc,hbd,hcd,hab.symm,hac.symm,
      had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hChB : edge b d∉physicalOrdinaryRim a b c d := by
    simp [physicalOrdinaryRim,edge_eq_iff,hab,hac,had,hbc,hbd,hcd,hab.symm,hac.symm,
      had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hDiag : ∃ e∈S,e∉R := by
    rw [hV'] at hV
    rcases (F.cover T).mp hV with rfl|rfl|rfl|rfl
    · exact ⟨edge a c,hE (by rw [F.ac_edges]; simp),
        fun h=>hChA (labelled_rim_edges_subset _ _ h)⟩
    · exact ⟨edge b d,hE (by rw [F.bd_edges]; simp),
        fun h=>hChB (labelled_rim_edges_subset _ _ h)⟩
    · exact ⟨edge a c,hE (by rw [F.nA_edges]; simp),
        fun h=>hChA (labelled_rim_edges_subset _ _ h)⟩
    · exact ⟨edge b d,hE (by rw [F.nB_edges]; simp),
        fun h=>hChB (labelled_rim_edges_subset _ _ h)⟩
  obtain ⟨e,he,hEx⟩ := hDiag
  have hC := Finset.card_le_card (Finset.insert_subset he hR)
  rw [Finset.card_insert_of_not_mem hEx,hRC] at hC
  exact ⟨h3,hC⟩

end
end JSP960.TrueFourCycle

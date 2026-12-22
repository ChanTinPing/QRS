module

public import TrueFourCycleRestoreHomogeneousMarkMean
public import TrueFourCycleRestoreHomogeneousFold
public import TrueFourCycleRestoreSingleDiagonalIncidence
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.PrefixMixture JSP960.RemovalTerminalLaw
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Classical
noncomputable section

theorem restore_face_in_full_suffix_iff {n : ℕ} (g : Graph)
    (hG : ∀ e∈g.toFinset,e.2<n) (T : Offer) :
    T∈suffixCatalog (physicalCompleteOffers n) g ↔ Eligible g T := by
  constructor
  · exact c4_suffix_catalog_eligible _ _ T
  · intro hE
    have hM := completeTriangleRoster_covers n g hG T hE
    unfold suffixCatalog liveProposals
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hM,hE⟩)

theorem restore_left_face_flag {n : ℕ} (a b c : Fin n) (g : Graph)
    (hG : ∀ e∈g.toFinset,e.2<n) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (T : Offer) (hT : faceVerts T={a.val,b.val,c.val}) :
    T∈suffixCatalog (physicalCompleteOffers n) g ↔
      edge a.val b.val∈g ∧ edge b.val c.val∈g ∧ edge a.val c.val∈g := by
  rw [restore_face_in_full_suffix_iff g hG T,eligible_iff_edges]
  simp only [←mem_faceEdges,restore_single_diag_left_three a b c T hT hab hac hbc,
    Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]

theorem restore_right_face_flag {n : ℕ} (a c d : Fin n) (g : Graph)
    (hG : ∀ e∈g.toFinset,e.2<n) (hac : a≠c) (had : a≠d) (hcd : c≠d)
    (U : Offer) (hU : faceVerts U={a.val,c.val,d.val}) :
    U∈suffixCatalog (physicalCompleteOffers n) g ↔
      edge c.val d.val∈g ∧ edge d.val a.val∈g ∧ edge a.val c.val∈g := by
  rw [restore_face_in_full_suffix_iff g hG U,eligible_iff_edges]
  simp only [←mem_faceEdges,restore_single_diag_right_three a c d U hU hac had hcd,
    Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]

set_option maxHeartbeats 950000 in
theorem restore_homo_axis_literal_mark_average_chart {n : ℕ} (a b c d : Fin n) (G : Graph)
    (hG : ∀ e∈G.toFinset,e.2<n) (hd : distinctCycle a b c d)
    (hD : 0<lowerCommonD n)
    (T U : Offer) (hT : faceVerts T={a.val,b.val,c.val}) (hU : faceVerts U={a.val,c.val,d.val}) :
    let os := suffixCatalog (physicalCompleteOffers n) G
    let l := univ.filter (fun i=>nativeRimEdges a b c d i∈G)
    let D := lowerCommonD n
    let c₀ := nativePrefixMeanDensity n G
    let f (i : Fin 4) := (if i∈l then benchmark D 1 else 0)-c₀
    let C := restoreHomogeneousSingleGate D c₀
    restoreHomogeneousAxisTerm n G a b c d =
      (if T∈os then C*(f 2*f 3) else 0)+(if U∈os then C*(f 0*f 1) else 0)+
        (if T∈os ∧ U∈os then restoreHomogeneousDiamondAmplitude D else 0) := by
  intro os l D c₀ f C
  let Q := benchmark D 1
  let A : Fin n→Fin n→ℝ := prefixAdjacency G
  let X (i j : Fin n) := Q*signedCenter A (c₀/Q) i j
  have hQ : 0<Q := benchmark_pos hD.le zero_le_one
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have hA (i j : Fin n) (h : i≠j) : A i j=if edge i.val j.val∈G then 1 else 0 := by
    simp [A,prefixAdjacency,h,canonicalEdge,edge]
    exact if_congr Iff.rfl rfl rfl
  have hX (i j : Fin n) (h : i≠j) : X i j=(if edge i.val j.val∈G then Q else 0)-c₀ := by
    unfold X signedCenter
    rw [ite_eq_right h,hA i j h,sub_zero,mul_sub,←mul_div_assoc,mul_div_cancel_left₀ _ hQ.ne']
    split <;> ring
  have hT' := restore_left_face_flag a b c G hG hab hac hbc T hT
  have hU' := restore_right_face_flag a c d G hG hac had hcd U hU
  have hAT : restoreTWeight A a b c=if T∈os then 1 else 0 := by
    unfold os restoreTWeight
    rw [hA a b hab,hA b c hbc,hA a c hac]
    simp only [hT']
    by_cases h₁ : edge a.val b.val∈G <;> by_cases h₂ : edge b.val c.val∈G <;>
      by_cases h₃ : edge a.val c.val∈G <;> simp [h₁,h₂,h₃]
  have hAU : restoreTWeight A c d a=if U∈os then 1 else 0 := by
    unfold os restoreTWeight
    rw [hA c d hcd,hA d a had.symm,hA c a hac.symm,edge_comm c.val a.val]
    simp only [hU']
    by_cases h₁ : edge c.val d.val∈G <;> by_cases h₂ : edge d.val a.val∈G <;>
      by_cases h₃ : edge a.val c.val∈G <;> simp [h₁,h₂,h₃]
  have h03 : X a d=f 3 := by
    simp [hX a d had,f,l,Q,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have h02 : X d c=f 2 := by
    simp [hX d c hcd.symm,f,l,Q,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have h11 : X c b=f 1 := by
    simp [hX c b hbc.symm,f,l,Q,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have h10 : X b a=f 0 := by
    simp [hX b a hab.symm,f,l,Q,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have hJoint : (T∈os ∧ U∈os) ↔
      edge a.val c.val∈G ∧ ∀ i,nativeRimEdges a b c d i∈G := by
    unfold os
    rw [hT',hU']
    constructor
    · rintro ⟨⟨h0,h1,hC⟩,⟨h2,h3,_⟩⟩
      exact ⟨hC,fun i=>by fin_cases i; exacts [h0,h1,h2,h3]⟩
    · rintro ⟨hC,h⟩
      exact ⟨⟨h 0,h 1,hC⟩,⟨h 2,h 3,hC⟩⟩
  unfold restoreHomogeneousAxisTerm
  change (C*restoreTWeight A a b c*(X a d*X d c)+C*restoreTWeight A c d a*(X c b*X b a))+
    restoreHomogeneousDiamondAmplitude D*restoreChordAxisCount G a b c d = _
  rw [hAT,hAU,h03,h02,h11,h10]
  unfold restoreChordAxisCount
  simp only [←hJoint]
  by_cases hT : T∈os <;> by_cases hU : U∈os <;> simp [hT,hU] <;> ring_nf <;> simp

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleDirectLiteralDomination
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section

theorem direct_named_roots_in_range {n : ℕ} (v : DirectFourLabels n) :
    directNamedRoots v⊆Finset.range n := by
  intro u hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_range.mpr (v.val j).isLt

def literal_direct_cross_price {n : ℕ} (v : DirectFourLabels n) (Z : Offer) (y x : ℕ)
    (hY : y∈directNamedRoots v) (hy : y∉faceVerts Z) (hx : x∈faceVerts Z)
    (hZ : faceVerts Z⊆directNamedRoots v) :
    DirectCrossPrice n (directNamedRoots v) Z (edge y x) := by
  classical
  have he := direct_crossing_face_certificate n Z y x hy hx
    (hZ.trans (direct_named_roots_in_range v))
  let f := Classical.choose he
  obtain ⟨hT,hF,hyE,hNE,hEq,hC⟩ := Classical.choose_spec he
  have hRoots : faceVerts Z∪{y}=directNamedRoots v := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hZ
      (Finset.singleton_subset_iff.mpr hY))
    rw [hC,direct_roots_card]
  exact ⟨y,f,hT,hF,hy,hyE,by rw [hEq,hC],hNE,hRoots⟩

structure LiteralDirectPartners {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) where
  finalA : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nA
    (labelledOrdinaryRimEdge v.val j)
  finalB : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nB
    (labelledOrdinaryRimEdge v.val j)
  shortAcA : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nA
    (edge (rotatedRoot v j 1) (rotatedRoot v j 2))
  shortAcB : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nB
    (edge (rotatedRoot v j 0) (rotatedRoot v j 2))
  shortBdA : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nA
    (edge (rotatedRoot v j 1) (rotatedRoot v j 3))
  shortBdB : DirectCrossPrice n (directNamedRoots v) (directChosenFaces v j).nB
    (edge (rotatedRoot v j 0) (rotatedRoot v j 3))

def literal_direct_partners {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    LiteralDirectPartners v j := by
  classical
  let a := rotatedRoot v j 0
  let b := rotatedRoot v j 1
  let c := rotatedRoot v j 2
  let d := rotatedRoot v j 3
  let X := directChosenFaces v j
  let V := directNamedRoots v
  have hV : V=({a,b,c,d}:Finset ℕ) := direct_rotated_roots v j
  have hTab : ∀ t : Fin 4,t+0≠t+1 ∧ t+0≠t+2 ∧ t+0≠t+3 ∧
      t+1≠t+2 ∧ t+1≠t+3 ∧ t+2≠t+3 := by decide
  have hDis {u w : Fin 4} (h : j+u≠j+w) :
      rotatedRoot v j u≠rotatedRoot v j w :=
    fun he=>h (v.property (Fin.val_injective he))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hTab j
  have hab : a≠b := hDis h₁
  have hac : a≠c := hDis h₂
  have had : a≠d := hDis h₃
  have hbc : b≠c := hDis h₄
  have hbd : b≠d := hDis h₅
  have hA : faceVerts X.nA⊆V := by rw [hV,X.nA_verts]; intro x hx; simp at hx ⊢; tauto
  have hB : faceVerts X.nB⊆V := by rw [hV,X.nB_verts]; intro x hx; simp at hx ⊢; tauto
  have haV : a∈V := by simp [hV]
  have hbV : b∈V := by simp [hV]
  have hAeq : faceVerts X.nA = {a,c,d} := X.nA_verts
  have hBeq : faceVerts X.nB = {b,c,d} := X.nB_verts
  have hAn : b∉faceVerts X.nA := by simp [hAeq,hab.symm,hbc,hbd]
  have hBn : a∉faceVerts X.nB := by simp [hBeq,hab,hac,had]
  have he : labelledOrdinaryRimEdge v.val j=edge a b := by
    simp [a,b,labelledOrdinaryRimEdge,rotatedRoot]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change DirectCrossPrice n V X.nA (labelledOrdinaryRimEdge v.val j)
    rw [he,edge_comm a b]
    exact literal_direct_cross_price v X.nA b a hbV hAn (by simp [hAeq]) hA
  · change DirectCrossPrice n V X.nB (labelledOrdinaryRimEdge v.val j)
    rw [he]
    exact literal_direct_cross_price v X.nB a b haV hBn (by simp [hBeq]) hB
  · exact literal_direct_cross_price v X.nA b c hbV hAn (by simp [hAeq]) hA
  · exact literal_direct_cross_price v X.nB a c haV hBn (by simp [hBeq]) hB
  · exact literal_direct_cross_price v X.nA b d hbV hAn (by simp [hAeq]) hA
  · exact literal_direct_cross_price v X.nB a d haV hBn (by simp [hBeq]) hB

end
end JSP960.TrueFourCycle

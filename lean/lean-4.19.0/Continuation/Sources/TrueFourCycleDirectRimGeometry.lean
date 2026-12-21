module

public import TrueFourCycleDirectLiteralScore
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival
noncomputable section

private theorem direct_face_on_three {a b c : ℕ}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ U : Offer,faceVerts U=({a,b,c}:Finset ℕ) := by
  classical
  rcases lt_or_gt_of_ne hab with h1|h1 <;>
    rcases lt_or_gt_of_ne hac with h2|h2 <;>
    rcases lt_or_gt_of_ne hbc with h3|h3
  · exact ⟨⟨a,b,c,h1,h3⟩,rfl⟩
  · exact ⟨⟨a,c,b,h2,h3⟩,by ext x; simp [faceVerts,or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨c,a,b,h2,h1⟩,by ext x; simp [faceVerts,or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨b,a,c,h1,h2⟩,by ext x; simp [faceVerts,or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨b,c,a,h3,h2⟩,by ext x; simp [faceVerts,or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨c,b,a,h3,h1⟩,by ext x; simp [faceVerts,or_comm,or_left_comm,or_assoc]⟩

theorem direct_three_face_edges {a b c : ℕ} {T : Offer}
    (h : faceVerts T=({a,b,c}:Finset ℕ)) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    T.edges.toFinset=({edge a b,edge a c,edge b c}:Finset Edge) := by
  classical
  have hab' : edge a b∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨by simp [h],by simp [h],hab⟩
  have hac' : edge a c∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨by simp [h],by simp [h],hac⟩
  have hbc' : edge b c∈faceEdges T := edge_mem_faceEdges_iff.mpr ⟨by simp [h],by simp [h],hbc⟩
  have hSub : ({edge a b,edge a c,edge b c}:Finset Edge)⊆faceEdges T := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> assumption
  refine (Finset.eq_of_subset_of_card_le hSub ?_).symm
  rw [faceEdges_card]
  simp [edge_eq_iff,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]

structure DirectOrdinaryFaces (a b c d : ℕ) where
  ac : Offer
  bd : Offer
  nA : Offer
  nB : Offer
  ac_verts : faceVerts ac={a,b,c}
  bd_verts : faceVerts bd={a,b,d}
  nA_verts : faceVerts nA={a,c,d}
  nB_verts : faceVerts nB={b,c,d}
  ac_edges : ac.edges.toFinset={edge a b,edge a c,edge b c}
  bd_edges : bd.edges.toFinset={edge a b,edge a d,edge b d}
  nA_edges : nA.edges.toFinset={edge a c,edge a d,edge c d}
  nB_edges : nB.edges.toFinset={edge b c,edge b d,edge c d}
  distinct_inc : ac≠bd
  distinct_non : nA≠nB
  cover : ∀ U,faceVerts U⊆({a,b,c,d}:Finset ℕ) ↔ U=ac∨U=bd∨U=nA∨U=nB

/-- Explicit four physical face names, only two incident and two
nonincident; every actually enabled internal offer is one of these.
In either incident face, its two other queries have exactly the
nonincident partner entries shown by the last two edge sets. -/
theorem direct_ordinary_four_faces (a b c d : ℕ)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    Nonempty (DirectOrdinaryFaces a b c d) := by
  classical
  obtain ⟨U,hU⟩ := direct_face_on_three hab hac hbc
  obtain ⟨V,hV⟩ := direct_face_on_three hab had hbd
  obtain ⟨A,hA⟩ := direct_face_on_three hac had hcd
  obtain ⟨B,hB⟩ := direct_face_on_three hbc hbd hcd
  have hUV : U≠V := by
    intro he
    have hh := congrArg faceVerts he
    rw [hU,hV] at hh
    have hi : c∈({a,b,d}:Finset ℕ) := by rw [←hh]; simp
    simp [hac.symm,hbc.symm,hcd] at hi
  have hAB : A≠B := by
    intro he
    have hh := congrArg faceVerts he
    rw [hA,hB] at hh
    have hi : a∈({b,c,d}:Finset ℕ) := by rw [←hh]; simp
    simp [hab,hac,had] at hi
  refine ⟨⟨U,V,A,B,hU,hV,hA,hB,
    direct_three_face_edges hU hab hac hbc,direct_three_face_edges hV hab had hbd,
    direct_three_face_edges hA hac had hcd,direct_three_face_edges hB hbc hbd hcd,
    hUV,hAB,?_⟩⟩
  intro F
  let R : Finset ℕ := {a,b,c,d}
  have hU' : faceVerts U⊆R := by rw [hU]; intro x hx; simp [R] at hx ⊢; tauto
  have hV' : faceVerts V⊆R := by rw [hV]; intro x hx; simp [R] at hx ⊢; tauto
  have hA' : faceVerts A⊆R := by rw [hA]; intro x hx; simp [R] at hx ⊢; tauto
  have hB' : faceVerts B⊆R := by rw [hB]; intro x hx; simp [R] at hx ⊢; tauto
  change faceVerts F⊆R ↔ _
  refine ⟨?_,?_⟩
  · intro hF
    let P := R.powersetCard 3
    have hP : P.card=4 := by
      rw [Finset.card_powersetCard]
      simp [R,hab,hac,had,hbc,hbd,hcd]
    have hAll : {faceVerts U,faceVerts V,faceVerts A,faceVerts B}⊆P := by
      intro G hG
      simp only [Finset.mem_insert,Finset.mem_singleton] at hG
      rcases hG with rfl|rfl|rfl|rfl <;> apply Finset.mem_powersetCard.mpr <;>
        exact ⟨by assumption,faceVerts_card _⟩
    have heq {X Y : Offer} (r : ℕ) (hr : r∈faceVerts X) (hn : r∉faceVerts Y) :
        faceVerts X≠faceVerts Y := by intro h; exact hn (h ▸ hr)
    have hUA : faceVerts U≠faceVerts A := heq b (by simp [hU]) (by simp [hA,hab.symm,hbc,hbd])
    have hUB : faceVerts U≠faceVerts B := heq a (by simp [hU]) (by simp [hB,hab,hac,had])
    have hVA : faceVerts V≠faceVerts A := heq b (by simp [hV]) (by simp [hA,hab.symm,hbc,hbd])
    have hVB : faceVerts V≠faceVerts B := heq a (by simp [hV]) (by simp [hB,hab,hac,had])
    have hUVe : faceVerts U≠faceVerts V := fun h=>hUV (offer_eq_of_verts_eq h)
    have hABe : faceVerts A≠faceVerts B := fun h=>hAB (offer_eq_of_verts_eq h)
    have hFull : {faceVerts U,faceVerts V,faceVerts A,faceVerts B}=P := by
      apply Finset.eq_of_subset_of_card_le hAll
      rw [hP]
      simp [hUVe,hUA,hUB,hVA,hVB,hABe]
    have hF' : faceVerts F∈P := Finset.mem_powersetCard.mpr ⟨hF,faceVerts_card _⟩
    rw [←hFull] at hF'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hF'
    exact hF'.imp offer_eq_of_verts_eq (Or.imp offer_eq_of_verts_eq
      (Or.imp offer_eq_of_verts_eq offer_eq_of_verts_eq))
  · rintro (rfl|rfl|rfl|rfl) <;> assumption

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleDirectNuisancePrice
public import TrueFourCycleNonincidentOrdinaryRimCells
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
noncomputable section

theorem direct_edge_endpoint_set (a b : ℕ) :
    ({(edge a b).1,(edge a b).2}:Finset ℕ)={a,b} := by
  rcases le_total a b with h|h
  · simp [edge_of_le h]
  · rw [edge_comm a b, edge_of_le h]
    ext w
    simp [or_comm]

/-- For every crossing query, the whole four-label geometry determines a
physical partner: the opposite edge in the nuisance face. This is valid
for a queried diagonal as well as for a queried rim. -/
theorem direct_crossing_face_certificate (n : ℕ) (Z : Offer) (y x : ℕ)
    (hy : y∉faceVerts Z) (hx : x∈faceVerts Z)
    (hf : faceVerts Z⊆Finset.range n) :
    let e := edge y x
    let roots := faceVerts Z∪{y}
    ∃ f : Edge,Z∈physicalCompleteOffers n ∧ f∈faceEdges Z ∧
      (y=e.1 ∨ y=e.2) ∧ e≠f ∧
      ({e.1,e.2,f.1,f.2}:Finset ℕ)=roots ∧ roots.card=4 := by
  classical
  intro e roots
  have hyx : y≠x := fun he=>hy (he ▸ hx)
  have hcard : roots.card=4 := by
    have hEq : roots=insert y (faceVerts Z) := by
      ext w; simp [roots,or_comm]
    rw [hEq,Finset.card_insert_of_not_mem hy,faceVerts_card]
  have hEnd : y=e.1∨y=e.2 := by
    rcases le_total y x with h|h
    · simp [e,edge_of_le h]
    · simp [e,edge_comm y x,edge_of_le h]
  have hE' : ({e.1,e.2}:Finset ℕ)={y,x} := direct_edge_endpoint_set y x
  have build (u v : ℕ) (hu : u∈faceVerts Z) (hv : v∈faceVerts Z) (hn : u≠v)
      (hSet : ({x,u,v}:Finset ℕ)=faceVerts Z) :
      ∃ f : Edge,Z∈physicalCompleteOffers n ∧ f∈faceEdges Z ∧
        (y=e.1∨y=e.2) ∧ e≠f ∧
        ({e.1,e.2,f.1,f.2}:Finset ℕ)=roots ∧ roots.card=4 := by
    let f := edge u v
    have hF : f∈faceEdges Z := edge_mem_faceEdges_iff.mpr ⟨hu,hv,hn⟩
    have hFV : ({f.1,f.2}:Finset ℕ)={u,v} := direct_edge_endpoint_set u v
    have hNE : e≠f := by
      intro h
      have hen : y∈({f.1,f.2}:Finset ℕ) := by rw [←h,hE']; simp
      rw [hFV] at hen
      rcases (show y=u∨y=v from by simpa using hen) with h|h
      · exact hy (h ▸ hu)
      · exact hy (h ▸ hv)
    refine ⟨f,mem_physicalCompleteOffers.mpr hf,hF,hEnd,hNE,?_,hcard⟩
    calc
      _ = ({e.1,e.2}:Finset ℕ)∪{f.1,f.2} := by
        ext w
        simp [or_comm,or_left_comm,or_assoc]
      _ = roots := by
        dsimp only [roots]
        rw [hE',hFV,←hSet]
        ext w
        simp [or_comm,or_left_comm,or_assoc]
  have hh : x=Z.a∨x=Z.b∨x=Z.c := by simpa [faceVerts] using hx
  rcases hh with rfl|rfl|rfl
  · exact build Z.b Z.c (by simp [faceVerts]) (by simp [faceVerts])
      (by have H := Z.bc; omega) rfl
  · exact build Z.a Z.c (by simp [faceVerts]) (by simp [faceVerts])
      (by have H := Z.ab; have H' := Z.bc; omega)
      (by ext w; simp [faceVerts,or_comm,or_left_comm,or_assoc])
  · exact build Z.a Z.b (by simp [faceVerts]) (by simp [faceVerts])
      (by have H := Z.ab; omega)
      (by ext w; simp [faceVerts,or_comm,or_left_comm,or_assoc])

end
end JSP960.TrueFourCycle

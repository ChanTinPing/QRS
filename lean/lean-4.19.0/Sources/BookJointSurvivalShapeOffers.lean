module

public import BookJointSurvivalShapeRequests
@[expose] public section

/-! Physical birth types depend only on the visible vertex and pivot. A
decoded request fixes that actual cutoff, bans the real parent, and
uses the exact native focus, with no view of independent tape marks. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def shapeBirthVerts (x : ℕ × Edge) : Finset ℕ := {x.1,x.2.1,x.2.2}

noncomputable def shapeBirthOffer (x : ℕ × Edge) : Offer := by
  classical
  exact if h : ∃ T : Offer, faceVerts T = shapeBirthVerts x
    then Classical.choose h else ⟨0,1,2,by decide,by decide⟩

theorem shapeBirthOffer_eq (x : ℕ × Edge) (T : Offer)
    (h : faceVerts T = shapeBirthVerts x) : shapeBirthOffer x = T := by
  classical
  let a : ∃ Q : Offer, faceVerts Q = shapeBirthVerts x := ⟨T,h⟩
  unfold shapeBirthOffer
  rw [dite_eq_left a]
  exact offer_eq_of_verts_eq ((Classical.choose_spec a).trans h.symm)

theorem BirthLog.shapeBorn_offer_eq {m : ℕ} (L : BirthLog m) (ty : Fin m → Offer)
    (hType : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) (i : Fin m) :
    shapeBirthOffer (L.label i,L.pivot i) = ty i := by
  apply shapeBirthOffer_eq
  simpa [shapeBirthVerts,BirthLog.pivot,edge_of_le (hOrient i),BirthLog.birthVertices] using hType i

noncomputable def LabelledPlane.shapeBan (F : LabelledPlane PhysicalShapeNode) : Finset Offer := by
  classical
  exact F.visibleBirthList.toFinset.image shapeBirthOffer

theorem BirthLog.shapeBan_eq {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hType : ∀ i, faceVerts (ty i) = L.birthVertices i) :
    (F.mapNodes L.visibleShapeNode).shapeBan = L.retainedBirthTypes M ty := by
  classical
  ext T
  simp only [LabelledPlane.shapeBan,Finset.mem_image,List.mem_toFinset,L.visibleBirthList_mem M F hT,
    BirthLog.retainedBirthTypes]
  constructor
  · rintro ⟨q,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,(L.shapeBorn_offer_eq ty hType hOrient i).symm.trans h⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(L.label i,L.pivot i),⟨i,hi,rfl⟩,L.shapeBorn_offer_eq ty hType hOrient i⟩

noncomputable def shapeRequestTime (prio : Offer → ℝ) (t : ℝ) : ShapeAssayRequest → ℝ
  | .inl _ => t
  | .inr p => prio (shapeBirthOffer p.2)

noncomputable def requestHostFocus (g : Graph) (x : ShapeAssayRequest) :
    Finset (JSP960.BookSingleSurvival.Catalog.HostEdge g) := by
  classical
  exact Finset.univ.filter (fun e => e.val ∈ shapeRequestFocus x)

namespace Timeline
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog

theorem requestHostFocus_eq {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (x : ShapeAssayRequest) (a : Call Root g os B)
    (h : (physicalCall a).focus = shapeRequestFocus x) :
    requestHostFocus g x = a.focus := by
  classical
  ext e
  simp only [requestHostFocus,Finset.mem_filter,Finset.mem_univ,true_and,← h]
  change e.val ∈ physicalFocus a.focus ↔ e ∈ a.focus
  simp [physicalFocus]

end Timeline
end JSP960.BookJointSurvival

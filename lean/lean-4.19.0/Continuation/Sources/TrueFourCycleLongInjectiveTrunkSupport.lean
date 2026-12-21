module

public import TrueFourCycleLongInjectiveTrunkDirection
public import TrueFourCycleIndependentOffShortTrunkLiteralReversal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def longInjectiveEdgeEnds (e : Edge) : Finset ℕ := {e.1,e.2}

def longInjectiveTrunkFaces {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) : Finset ℕ :=
  D.foldr (fun a F=>faceVerts a.face.val∪F) ∅

def longInjectiveTrunkBirths {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) : List ℕ :=
  D.map (fun a=>degreeGateThird a.start.val a.face.val)

theorem longInjective_trunk_faces_reverse {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) :
    longInjectiveTrunkFaces (D.reverse.map OffNativeTrunkStep.flip)=longInjectiveTrunkFaces D := by
  have hMem (A : List (OffNativeTrunkStep G T)) (v : ℕ) :
      v∈longInjectiveTrunkFaces A ↔ ∃ a∈A,v∈faceVerts a.face.val := by
    induction A with
    | nil => simp [longInjectiveTrunkFaces]
    | cons a A ih =>
      simp only [longInjectiveTrunkFaces,List.foldr_cons,mem_union,List.mem_cons]
      change (v∈faceVerts a.face.val∨v∈longInjectiveTrunkFaces A)↔_
      rw [ih]
      constructor
      · rintro (ha|⟨b,hb,hV⟩)
        · exact ⟨a,Or.inl rfl,ha⟩
        · exact ⟨b,Or.inr hb,hV⟩
      · rintro ⟨b,h|h,hV⟩
        · subst b
          exact Or.inl hV
        · exact Or.inr ⟨b,h,hV⟩
  ext v
  rw [hMem,hMem]
  constructor
  · rintro ⟨a,ha,hv⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,List.mem_reverse.mp hb,hv⟩
  · rintro ⟨a,ha,hv⟩
    exact ⟨a.flip,List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩,hv⟩

theorem longInjective_trunk_step_face {G : Graph} {T : Finset Offer}
    (hw : ∀ t∈T,Eligible G t) (t : CutFace T) (f : CutEdge G)
    (h : f∈physicalFace G T hw t) :
    longInjectiveEdgeEnds f.val ⊆ faceVerts t.val := by
  have H := face_edge_endpoints ((mem_physicalFace G T hw t f).mp h)
  intro v hv
  simp only [longInjectiveEdgeEnds,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  exacts [H.1,H.2]

theorem longInjective_trunk_support_induction {G : Graph} {T : Finset Offer}
    (hw : ∀ t∈T,Eligible G t) (D : List (OffNativeTrunkStep G T)) :
    ∀ f e (Old : Finset ℕ), offNativeTrunkChain hw f D e →
      longInjectiveEdgeEnds f.val⊆Old →
      Old∪(longInjectiveTrunkBirths D).toFinset=Old∪longInjectiveTrunkFaces D ∧
      longInjectiveEdgeEnds e.val⊆Old∪longInjectiveTrunkFaces D := by
  induction D with
  | nil =>
    intro f e Old h hOld
    change f=e at h
    subst e
    simpa [longInjectiveTrunkBirths,longInjectiveTrunkFaces] using hOld
  | cons a D ih =>
    intro f e Old h hOld
    let z := degreeGateThird a.start.val a.face.val
    have hF := off_faceVerts_eq_endpoints_third a.face.val a.start.val
      (mem_faceEdges.mp ((mem_physicalFace G T hw a.face a.start).mp h.2.1))
    have hO : Old∪faceVerts a.face.val=insert z Old := by
      rw [hF]
      ext v
      simp only [mem_union,mem_insert,mem_singleton,z]
      have h₁ : a.start.val.1∈Old := hOld (by rw [←h.1];simp [longInjectiveEdgeEnds])
      have h₂ : a.start.val.2∈Old := hOld (by rw [←h.1];simp [longInjectiveEdgeEnds])
      constructor
      · rintro (hv|he|he|he)
        · exact Or.inr hv
        · exact Or.inr (he.symm ▸ h₁)
        · exact Or.inr (he.symm ▸ h₂)
        · exact Or.inl he
      · rintro (he|he)
        · exact Or.inr (Or.inr (Or.inr he))
        · exact Or.inl he
    have hSub : longInjectiveEdgeEnds a.finish.val⊆insert z Old := by
      rw [←hO]
      exact (longInjective_trunk_step_face hw a.face a.finish h.2.2.1).trans
        Finset.subset_union_right
    have H := ih a.finish e (insert z Old) h.2.2.2.2 hSub
    have hEq :
        Old∪(longInjectiveTrunkBirths (a::D)).toFinset=insert z Old∪(longInjectiveTrunkBirths D).toFinset := by
      ext v
      simp only [longInjectiveTrunkBirths,List.map_cons,List.toFinset_cons,mem_union,mem_insert,z]
      tauto
    constructor
    · rw [hEq,H.1,←hO]
      exact Finset.union_assoc _ _ _
    · change longInjectiveEdgeEnds e.val⊆Old∪(faceVerts a.face.val∪longInjectiveTrunkFaces D)
      rw [←Finset.union_assoc,hO]
      exact H.2

theorem longInjective_trunk_births_backward {G : Graph} {T : Finset Offer}
    (hw : ∀ t∈T,Eligible G t) (D : List (OffNativeTrunkStep G T)) :
    ∀ f e,offNativeTrunkChain hw f D e →
      longInjectiveBackwardBirths f (D.map OffNativeTrunkStep.move)=longInjectiveTrunkBirths D := by
  induction D with
  | nil => intro f e h; rfl
  | cons a D ih =>
    intro f e h
    change degreeGateThird f.val a.face.val::
      longInjectiveBackwardBirths a.finish (D.map OffNativeTrunkStep.move)=
      degreeGateThird a.start.val a.face.val::longInjectiveTrunkBirths D
    rw [h.1,ih a.finish e h.2.2.2.2]

/-- Forward trunk labels plus the final fresh birth, and reverse trunk
labels plus the full fork face, mark literally the same set. -/
theorem longInjective_trunk_true_support_join {G : Graph} {T : Finset Offer}
    (hw : ∀ t∈T,Eligible G t) (e f : CutEdge G) (D : List (OffNativeTrunkStep G T))
    (hD : offNativeTrunkChain hw e D f) (t : CutFace T)
    (ht : f∈physicalFace G T hw t) :
    let R := D.reverse.map OffNativeTrunkStep.flip
    let fw := longInjectiveTrunkBirths D++[degreeGateThird f.val t.val]
    longInjectiveEdgeEnds e.val∪fw.toFinset=
      faceVerts t.val∪(longInjectiveBackwardBirths f (R.map OffNativeTrunkStep.move)).toFinset := by
  intro R fw
  let E := longInjectiveEdgeEnds e.val
  let F := faceVerts t.val
  let S := longInjectiveTrunkFaces D
  let x := degreeGateThird f.val t.val
  have hRev := off_native_trunk_chain_reverse hw D e f hD
  have hB := longInjective_trunk_support_induction hw R f e F hRev
    (longInjective_trunk_step_face hw t f ht)
  have hA := longInjective_trunk_support_induction hw D e f E hD Finset.Subset.rfl
  rw [longInjective_trunk_faces_reverse] at hB
  have hF : F=longInjectiveEdgeEnds f.val∪({x}:Finset ℕ) := by
    unfold F
    rw [off_faceVerts_eq_endpoints_third t.val f.val (mem_faceEdges.mp
      ((mem_physicalFace G T hw t f).mp ht))]
    ext v
    simp [longInjectiveEdgeEnds,x,or_assoc]
  rw [longInjective_trunk_births_backward hw R f e hRev,hB.1]
  change E∪(longInjectiveTrunkBirths D++[x]).toFinset=F∪S
  rw [List.toFinset_append,←Finset.union_assoc,hA.1]
  have hSingleton : ([x]:List ℕ).toFinset={x} := by simp
  rw [hSingleton]
  ext v
  have h₁ : v∈longInjectiveEdgeEnds f.val→v∈E∨v∈S := fun hv=>mem_union.mp (hA.2 hv)
  have h₂ : v∈E→v∈F∨v∈S := fun hv=>mem_union.mp (hB.2 hv)
  simp only [mem_union,mem_singleton]
  have hFx : v∈F ↔ v∈longInjectiveEdgeEnds f.val∨v=x := by rw [hF];simp only [mem_union,mem_singleton]
  constructor
  · rintro ((h|h)|h)
    · exact h₂ h
    · exact Or.inr h
    · exact Or.inl (hFx.mpr (Or.inr h))
  · rintro (h|h)
    · rcases hFx.mp h with hf|hx
      · exact Or.inl (h₁ hf)
      · exact Or.inr hx
    · exact Or.inl (Or.inr h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

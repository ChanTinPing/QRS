module

public import TrueFourCycleNativeCanonicalPortWord
public import TrueFourCycleNativePrivateInvokedPrefixes
public import BookJointSurvivalFullAssays
@[expose] public section

/-! A clean prefix or a merely declared appended chronology has a
deterministic retained-support height bound from its recorded call
words. No artificial assignment of real times to the declared
marker ancestry is needed for this geometric bound. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {m : ℕ}

def physicalAncestors (T : ResourceForest Edge) (a : Edge) : Finset Edge := by
  classical exact T.nodes.filter (fun e=>Relation.ReflTransGen T.step e a)

theorem physicalAncestors_of_root (T : ResourceForest Edge) (a : Edge)
    (ha : a∈T.nodes) (hRoot : T.parent a=none) :
    physicalAncestors T a={a} := by
  classical
  ext e
  simp only [physicalAncestors,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,hPath⟩
    rcases hPath.cases_tail with rfl|⟨p,_,hp⟩
    · rfl
    · have hh := hp.2.2
      rw [hRoot] at hh
      cases hh
  · rintro rfl
    exact ⟨ha,.refl⟩

theorem physicalAncestors_of_parent (T : ResourceForest Edge) (a b : Edge)
    (ha : a∈T.nodes) (hp : T.parent a=some b) :
    physicalAncestors T a=insert a (physicalAncestors T b) := by
  classical
  ext e
  simp only [physicalAncestors,Finset.mem_filter,Finset.mem_insert]
  constructor
  · rintro ⟨hm,hPath⟩
    rcases hPath.cases_tail with rfl|⟨p,hP,hStep⟩
    · exact Or.inl rfl
    · have he : p=b := Option.some.inj (hStep.2.2.symm.trans hp)
      exact Or.inr ⟨hm,he ▸ hP⟩
  · rintro (rfl|⟨he,hPath⟩)
    · exact ⟨ha,.refl⟩
    · exact ⟨he,hPath.tail ⟨T.closed a ha b hp,ha,hp⟩⟩

theorem registered_port_word_ancestor_card
    (L : BirthLog m) (ban : Finset Offer)
    {e : Edge} {w : List (OfferType (trimOffers os ban))}
    (h : RegisteredPortWord L ban e w) :
    (physicalAncestors L.asResourceForest e).card≤w.length+1 := by
  classical
  induction h with
  | @root e he =>
    have hMem : e∈L.asResourceForest.nodes := L.ordinaryWithin (Finset.mem_union_left _ he)
    have hNone : L.asResourceForest.parent e=none := by
      change L.resourceParent e=none
      have hNo : ¬∃ p : Fin m×Bool,edge (L.label p.1) (L.parent p.1 p.2)=e := by
        rintro ⟨p,hp⟩
        exact L.bornEdge_not_seed p.1 p.2 (by change edge (L.label p.1) (L.parent p.1 p.2)∈L.seed; rwa [hp])
      simp [BirthLog.resourceParent,hNo]
    rw [physicalAncestors_of_root L.asResourceForest e hMem hNone]
    simp
  | @born i b T w hT hRec ih =>
    have hMem : L.bornEdge i b∈L.asResourceForest.nodes := L.ordinaryWithin (L.bornEdge_ordinary i b)
    rw [physicalAncestors_of_parent L.asResourceForest _ _ hMem (L.resourceParent_birth i b)]
    exact (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)

theorem clean_bounded_port_words_bound_retained_ancestry
    (L : BirthLog m) (ban : Finset Offer) (marks : Finset Edge) (B : ℕ)
    (hWords : ∀ e∈L.asResourceForest.nodes,∃ w : List (OfferType (trimOffers os ban)),
      RegisteredPortWord L ban e w ∧ w.length≤B) :
    (L.asResourceForest.retain marks).card≤marks.card*(B+1) := by
  classical
  have hSub : L.asResourceForest.retain marks⊆marks.biUnion (physicalAncestors L.asResourceForest) := by
    intro e he
    obtain ⟨he,mark,hm,hR⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨mark,hm,Finset.mem_filter.mpr ⟨he,hR⟩⟩
  have hOne (e : Edge) : (physicalAncestors L.asResourceForest e).card≤B+1 := by
    by_cases he : e∈L.asResourceForest.nodes
    · obtain ⟨w,hw,hL⟩ := hWords e he
      exact (registered_port_word_ancestor_card L ban hw).trans (Nat.add_le_add_right hL 1)
    · have hN : physicalAncestors L.asResourceForest e=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hm,hR⟩ := Finset.mem_filter.mp hx
        rcases hR.cases_tail with rfl|⟨y,_,hStep⟩
        · exact he hm
        · exact he hStep.2.1
      simp [hN]
  calc
    _ ≤ (marks.biUnion (physicalAncestors L.asResourceForest)).card := Finset.card_le_card hSub
    _ ≤ ∑ e∈marks,(physicalAncestors L.asResourceForest e).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈marks,(B+1) := Finset.sum_le_sum (fun e _=>hOne e)
    _ = _ := by simp

set_option maxHeartbeats 2900000 in
theorem actual_clean_static_ancestry_depth_from_calls
    {Root : Type*} {B M : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (h : Chronology (actualPresentation Root g os B hinit) seen xs) (hc : Causal nextCall (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (hBound : ∀ c o,Action.invoke c o∈xs→c.history.back.length<M)
    (hBlocks : ∀ c o,Action.invoke c o∈xs→∃ r localTrace,
      localTrace⊆xs ∧ (physicalCall r).focus⊆seed ∧ r.history.back=[] ∧
      Causal nextCall ({r},∅) localTrace ∧ Action.invoke c o∈localTrace)
    (hUntruncated : ∀ c o,Action.invoke c o∈xs→c.history.back.length<B)
    (marks : Finset Edge) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset := fun e he=>
      List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    (L.asResourceForest.retain marks).card≤marks.card*(M+1) := by
  classical
  intro P hHost hSeed L
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hOrd (e : Edge) (he : e∈L.asResourceForest.nodes) : e∈L.ordinary := by
    by_contra hNo
    have hExtra : e∈L.extra := Finset.mem_sdiff.mpr ⟨he,hNo⟩
    simp [hEx] at hExtra
  apply clean_bounded_port_words_bound_retained_ancestry (os:=os) L ban marks M
  intro e he
  rcases Finset.mem_union.mp (hOrd e he) with hRoot|hBirth
  · exact ⟨[],.root hRoot,by simp⟩
  · obtain ⟨⟨i,b⟩,_,hE⟩ := Finset.mem_image.mp hBirth
    have hE' : e=L.bornEdge i b := hE.symm
    let T := actualBirthType hinit seen xs i
    have hT : faceVerts T=L.birthVertices i := canonical_actual_birth_verts hinit hHost h hCanon hSeed i
    let v := (firstIntroductions seen (timelineVisits P xs)).get i
    have hv : v∈firstIntroductions seen (timelineVisits P xs) := List.get_mem _ _
    obtain ⟨u,w,c,o,hX,hV,_⟩ := firstIntro_actual_birth P hv
    have hO : Action.invoke c o∈xs := hX.symm ▸ List.mem_append_right u List.mem_cons_self
    have hCat : o∈P.catalog c := (h.invoked_face_known P hO).1
    have ho : P.kind o=T := by
      change P.kind o=v.face
      rw [hV,(visit_spec P hCat).1]
    have hOff : ¬faceEdges (P.kind o)⊆seed := by
      intro hS
      apply L.bornEdge_not_seed i b
      apply hS
      rw [ho,L.birthFace_edges i hT]
      cases b <;> simp [BirthLog.bornEdge]
    obtain ⟨j,hJ,hPiv,_⟩ := clean_noncore_invocation_has_birth_step P hHost h hc hCanon hAll hRoots
      os.toFinset (fun _=>List.mem_toFinset.mpr) hClean c o hO hOff
    have hj : j=i := L.birthVertices_injective (hJ.symm.trans ((congrArg faceVerts ho).trans hT))
    subst j
    obtain ⟨r,ys,hy,hR,hRW,hCa,hIO⟩ := hBlocks c o hO
    have hRead := invoke_member_keeps_caller_read hCa hIO
    have hCanonWord := (actual_clean_caller_has_canonical_word hinit h hc hy hCanon hAll hRoots
      ban hBan hClean r hR hRW hCa (fun c o hh=>hUntruncated c o (hy hh)) c o hRead).1
    have hOff' : o.2.val∉ban :=
      fun hIn=>hOff ((hBan _ (List.mem_toFinset.mp o.2.property)).mp hIn)
    let u := trimmedPresentType ban o.2 hOff'
    have hu : faceVerts u.val=L.birthVertices i := hJ
    refine ⟨u::ordinaryPrivateTail ban c.history.back,?_,?_⟩
    · rw [hE']
      exact .born i b u hu (hCanonWord _ hPiv)
    · simp only [List.length_cons]
      have hL := ordinaryPrivateTail_length_le ban c.history.back
      have hD := hBound c o hO
      omega

theorem retained_births_card_le_physical_ancestry (L : BirthLog m) (marks : Finset Edge) :
    (L.retainedBirths marks).card≤(L.asResourceForest.retain marks).card := by
  classical
  have hW (i : Fin m) (hi : i∈L.retainedBirths marks) :
      ∃ b,L.bornEdge i b∈L.asResourceForest.retain marks := (Finset.mem_filter.mp hi).2
  let f (i : Fin m) := if h : i∈L.retainedBirths marks then L.bornEdge i (Classical.choose (hW i h)) else (0,0)
  have hEval (i : Fin m) (hi : i ∈ L.retainedBirths marks) :
      f i = L.bornEdge i (Classical.choose (hW i hi)) := by
    unfold f
    exact dite_eq_left hi
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    change f i ∈ L.asResourceForest.retain marks
    rw [hEval i hi]
    exact Classical.choose_spec (hW i hi)
  · intro i hi j hj hEq
    rw [hEval i hi, hEval j hj] at hEq
    have hPair : (i,Classical.choose (hW i hi))=(j,Classical.choose (hW j hj)) :=
      L.birth_code_injective hEq
    exact congrArg Prod.fst hPair

end
end JSP960.TrueFourCycle


module

public import BookJointSurvivalChainPartition
@[expose] public section

/-! Assign each retained physical clock to one chain coordinate.
When both spokes are selected, choose one deterministic representative,
never charging the same uniform clock twice. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def BirthLog.clockRepresentative {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) (i : Fin m) : Edge := by
  classical
  exact if L.bornEdge i false ∈ L.asResourceForest.retain marks
    then L.bornEdge i false else L.bornEdge i true

theorem BirthLog.rep_is_born {m : ℕ} (L : BirthLog m) (marks : Finset Edge) (i : Fin m) :
    ∃ b, L.clockRepresentative marks i = L.bornEdge i b := by
  classical
  unfold BirthLog.clockRepresentative
  split
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem BirthLog.rep_in_retained {m : ℕ} (L : BirthLog m) (marks : Finset Edge) {i : Fin m}
    (hi : i ∈ L.retainedBirths marks) :
    L.clockRepresentative marks i ∈ L.asResourceForest.retain marks := by
  classical
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  unfold BirthLog.clockRepresentative
  split
  · assumption
  · rename_i hf
    cases b
    · exact (hf hb).elim
    · exact hb

theorem BirthLog.rep_in_chain {m : ℕ} (L : BirthLog m) (marks : Finset Edge) {i : Fin m}
    (hi : i ∈ L.retainedBirths marks) :
    L.clockRepresentative marks i ∈ (L.asResourceForest.chainForest marks).nodes := by
  apply (L.asResourceForest.mem_chainNodes_iff marks _).mpr
  refine ⟨L.rep_in_retained marks hi,?_⟩
  obtain ⟨b,hb⟩ := L.rep_is_born marks i
  change L.resourceParent (L.clockRepresentative marks i) ≠ none
  rw [hb,BirthLog.bornEdge,L.resourceParent_birth]
  simp

theorem BirthLog.clockRepresentative_injective {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    Function.Injective (L.clockRepresentative marks) := by
  intro i j h
  obtain ⟨a,ha⟩ := L.rep_is_born marks i
  obtain ⟨b,hb⟩ := L.rep_is_born marks j
  rw [ha,hb] at h
  have he : (i,a) = (j,b) := L.birth_code_injective h
  exact congrArg Prod.fst he

noncomputable def BirthLog.resourceType {m : ℕ} (L : BirthLog m) (birthType : Fin m → Offer)
    (e : Edge) : Offer := by
  classical
  exact if h : ∃ i b, e = L.bornEdge i b then birthType (Classical.choose h)
    else ⟨0,1,2,by decide,by decide⟩

theorem BirthLog.resourceType_born {m : ℕ} (L : BirthLog m) (birthType : Fin m → Offer)
    (i : Fin m) (b : Bool) : L.resourceType birthType (L.bornEdge i b) = birthType i := by
  classical
  have h : ∃ j a, L.bornEdge i b = L.bornEdge j a := ⟨i,b,rfl⟩
  obtain ⟨a,ha⟩ := Classical.choose_spec h
  have hCode : (i,b) = (Classical.choose h,a) := L.birth_code_injective ha
  have hi := congrArg Prod.fst hCode
  rw [BirthLog.resourceType,dite_eq_left h]
  exact congrArg birthType hi.symm

theorem BirthLog.resourceType_owned_on_chain {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) (hT : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    {e : Edge} (he : e ∈ (L.asResourceForest.chainForest marks).nodes) :
    L.ownsType e (L.resourceType birthType e) := by
  have h := (L.asResourceForest.mem_chainNodes_iff marks e).mp he
  cases heP : L.resourceParent e with
  | none => exact (h.2 heP).elim
  | some p =>
    obtain ⟨i,b,hI⟩ := L.has_birthCode_if_parent heP
    rw [hI,L.resourceType_born]
    exact ⟨i,b,rfl,hT i⟩

noncomputable def BirthLog.clockChains {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) (root : Edge) : List Offer :=
  ((L.asResourceForest.chainForest marks).pathComponent
    ((L.retainedBirths marks).image (L.clockRepresentative marks)) root).map (L.resourceType birthType)

theorem BirthLog.clockChains_via_birth {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) {root : Edge} {T : Offer} (h : T ∈ L.clockChains marks birthType root) :
    ∃ i ∈ L.retainedBirths marks, birthType i = T ∧
      Relation.ReflTransGen (L.asResourceForest.chainForest marks).step root
        (L.clockRepresentative marks i) := by
  obtain ⟨e,he,hType⟩ := List.mem_map.mp h
  obtain ⟨heRep,hP⟩ := ((L.asResourceForest.chainForest marks).pathComponent_mem _ _ _).mp he
  obtain ⟨i,hi,hr⟩ := Finset.mem_image.mp heRep
  obtain ⟨b,hb⟩ := L.rep_is_born marks i
  refine ⟨i,hi,?_,hr.symm ▸ hP⟩
  rw [← hr,hb,L.resourceType_born] at hType
  exact hType

theorem BirthLog.all_retained_clock_covered {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) {i : Fin m}
    (hi : i ∈ L.retainedBirths marks) :
    ∃ r ∈ roots (L.asResourceForest.chainForest marks).nodes (L.asResourceForest.chainForest marks).parent,
      birthType i ∈ L.clockChains marks birthType r := by
  let T := L.asResourceForest.chainForest marks
  obtain ⟨r,hr,hR⟩ := T.root_ancestry_exists (L.clockRepresentative marks i) (L.rep_in_chain marks hi)
  refine ⟨r,hr,List.mem_map.mpr ⟨L.clockRepresentative marks i,?_,?_⟩⟩
  · exact (T.pathComponent_mem _ _ _).mpr ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,hR⟩
  · obtain ⟨b,hb⟩ := L.rep_is_born marks i
    rw [hb,L.resourceType_born]

theorem BirthLog.birthType_injective {m : ℕ} (L : BirthLog m) (birthType : Fin m → Offer)
    (hT : ∀ i, faceVerts (birthType i) = L.birthVertices i) : Function.Injective birthType := by
  intro i j h
  exact L.birthVertices_injective ((hT i).symm.trans ((congrArg faceVerts h).trans (hT j)))

theorem BirthLog.clockChains_disjoint {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) (hT : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    {r q : Edge} (hr : r ∈ roots (L.asResourceForest.chainForest marks).nodes
      (L.asResourceForest.chainForest marks).parent)
    (hq : q ∈ roots (L.asResourceForest.chainForest marks).nodes
      (L.asResourceForest.chainForest marks).parent) (hne : r ≠ q) :
    (L.clockChains marks birthType r).Disjoint (L.clockChains marks birthType q) := by
  apply List.disjoint_left.mpr
  intro t hA hB
  obtain ⟨i,_,hi,hP⟩ := L.clockChains_via_birth marks birthType hA
  obtain ⟨j,_,hj,hQ⟩ := L.clockChains_via_birth marks birthType hB
  have hEq := L.birthType_injective birthType hT (hi.trans hj.symm)
  subst j
  exact hne ((L.asResourceForest.chainForest marks).root_ancestry_unique hr hq hP hQ)

theorem BirthLog.clockChains_nodup {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) (hT : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    (r : Edge) : (L.clockChains marks birthType r).Nodup := by
  let T := L.asResourceForest.chainForest marks
  unfold BirthLog.clockChains
  apply (T.pathComponent_nodup _ _).map_on
  intro e he f hf hEq
  obtain ⟨i,_,hE⟩ := Finset.mem_image.mp ((T.pathComponent_mem _ _ _).mp he).1
  obtain ⟨j,_,hF⟩ := Finset.mem_image.mp ((T.pathComponent_mem _ _ _).mp hf).1
  obtain ⟨a,ha⟩ := L.rep_is_born marks i
  obtain ⟨b,hb⟩ := L.rep_is_born marks j
  rw [← hE,← hF,ha,hb,L.resourceType_born,L.resourceType_born] at hEq
  have hinj := L.birthType_injective birthType hT hEq
  exact hE.symm.trans ((congrArg (L.clockRepresentative marks) hinj).trans hF)

end JSP960.BookJointSurvival

module

public import BookJointSurvivalBirthLog
@[expose] public section

/-!
Recover the chronological geometry from the list of invoked triangles.
Candidate-clock reads are not entries in this list.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

structure PivotVisit where
  face : Offer
  pivot : Bool → ℕ
  third : ℕ
  left_mem : pivot false ∈ faceVerts face
  right_mem : pivot true ∈ faceVerts face
  third_mem : third ∈ faceVerts face
  pivot_ne : pivot false ≠ pivot true
  third_ne : ∀ b, third ≠ pivot b

theorem PivotVisit.pivot_in_face (V : PivotVisit) :
    edge (V.pivot false) (V.pivot true) ∈ faceEdges V.face :=
  edge_mem_faceEdges_iff.mpr ⟨V.left_mem,V.right_mem,V.pivot_ne⟩

theorem PivotVisit.spoke_in_face (V : PivotVisit) (b : Bool) :
    edge V.third (V.pivot b) ∈ faceEdges V.face := by
  apply edge_mem_faceEdges_iff.mpr
  exact ⟨V.third_mem,(by cases b; exact V.left_mem; exact V.right_mem),V.third_ne b⟩

inductive VisitTrace (host : Finset Edge) : Finset ℕ → List PivotVisit → Prop where
  | nil (seen) : VisitTrace host seen []
  | cons {seen V vs} (hFace : faceEdges V.face ⊆ host)
      (hPivot : ∀ b, V.pivot b ∈ seen)
      (htail : VisitTrace host (insert V.third seen) vs) :
      VisitTrace host seen (V :: vs)

inductive IntroductionTrace (host : Finset Edge) : Finset ℕ → List PivotVisit → Prop where
  | nil (seen) : IntroductionTrace host seen []
  | cons {seen V vs} (hFace : faceEdges V.face ⊆ host)
      (hPivot : ∀ b, V.pivot b ∈ seen) (hNew : V.third ∉ seen)
      (htail : IntroductionTrace host (insert V.third seen) vs) :
      IntroductionTrace host seen (V :: vs)

def firstIntroductions (seen : Finset ℕ) : List PivotVisit → List PivotVisit
  | [] => []
  | V :: vs =>
    if V.third ∈ seen then firstIntroductions (insert V.third seen) vs
    else V :: firstIntroductions (insert V.third seen) vs

theorem VisitTrace.first_legal {host : Finset Edge} {seen : Finset ℕ}
    {visits : List PivotVisit} (h : VisitTrace host seen visits) :
    IntroductionTrace host seen (firstIntroductions seen visits) := by
  induction h with
  | nil => exact .nil _
  | @cons seen V vs hF hP _ ih =>
    by_cases h : V.third ∈ seen
    · rw [firstIntroductions,ite_eq_left h,Finset.insert_eq_of_mem h] at *
      exact ih
    · rw [firstIntroductions,ite_eq_right h]
      exact .cons hF hP h ih

def introductionLabels (vs : List PivotVisit) : List ℕ := vs.map PivotVisit.third

def introductionRank (vs : List PivotVisit) (x : ℕ) : ℕ :=
  if x ∈ introductionLabels vs then (introductionLabels vs).idxOf x + 1 else 0

private theorem IntroductionTrace.excluded {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs) :
    ∀ x ∈ seen, x ∉ introductionLabels vs := by
  induction h with
  | nil => simp [introductionLabels]
  | @cons seen V vs _ _ hN _ ih =>
    intro x hx
    simp only [introductionLabels,List.map_cons,List.mem_cons,not_or]
    exact ⟨fun he => hN (he ▸ hx),ih x (Finset.mem_insert_of_mem hx)⟩

theorem IntroductionTrace.nodup_labels {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs) :
    (introductionLabels vs).Nodup := by
  induction h with
  | nil => simp [introductionLabels]
  | @cons seen V vs _ _ _ htail ih =>
    exact List.nodup_cons.mpr ⟨htail.excluded _ (Finset.mem_insert_self _ _),ih⟩

private theorem IntroductionTrace.face_in_host {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs) :
    ∀ V ∈ vs, faceEdges V.face ⊆ host := by
  induction h with
  | nil => simp
  | @cons seen V vs hF _ _ _ ih =>
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hF
    · exact ih U hU

private theorem IntroductionTrace.earlier_label {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs)
    (i : ℕ) (hi : i < vs.length) (b : Bool) :
    vs[i].pivot b ∈ seen ∨
      ∃ (j : ℕ) (hj : j < vs.length), j < i ∧ vs[j].third = vs[i].pivot b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons seen V vs _ hP _ _ ih =>
    cases i with
    | zero => exact Or.inl (hP b)
    | succ j =>
      have hj : j < vs.length := by simpa using hi
      rcases ih j hj with hseen | ⟨a,ha,haj,heq⟩
      · rcases Finset.mem_insert.mp hseen with hV | hs
        · exact Or.inr ⟨0,by simp,by omega,hV.symm⟩
        · exact Or.inl hs
      · exact Or.inr ⟨a+1,by simpa,by omega,heq⟩

theorem IntroductionTrace.rank_of_get {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs) (i : Fin vs.length) :
    introductionRank vs (vs.get i).third = i.val+1 := by
  have hi : i.val < (introductionLabels vs).length := by simp [introductionLabels]
  have he : (introductionLabels vs)[i.val] = (vs.get i).third := by simp [introductionLabels]
  have hm := List.getElem_mem (l:=introductionLabels vs) hi
  have hIdx := h.nodup_labels.idxOf_getElem i.val hi
  rw [he] at hm hIdx
  rw [introductionRank,ite_eq_left hm,hIdx]

theorem IntroductionTrace.rank_inj_positive {host : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (_h : IntroductionTrace host seen vs)
    (x y : ℕ) (hx : 0 < introductionRank vs x)
    (heq : introductionRank vs x = introductionRank vs y) : x = y := by
  have hy : 0 < introductionRank vs y := heq ▸ hx
  have hxM : x ∈ introductionLabels vs := by
    by_contra hN
    simp [introductionRank,hN] at hx
  have hyM : y ∈ introductionLabels vs := by
    by_contra hN
    simp [introductionRank,hN] at hy
  apply (List.idxOf_inj hxM).mp
  simpa [introductionRank,hxM,hyM] using heq

/-- A physical trace gives an actual enrollment and its acyclic resource
forest, with no separately assumed ranks, birth ownership, or slot sizes. -/
def IntroductionTrace.toBirthLog {host seed : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) :
    BirthLog vs.length := {
  host := host
  seed := seed
  initial := seen
  label := fun i => (vs.get i).third
  parent := fun i => (vs.get i).pivot
  rank := introductionRank vs
  hostCanonical := hCanon
  seedWithin := hSeed
  initRank := fun x hx => by simp [introductionRank,h.excluded x hx]
  labelInj := fun i j hij => by
    have hi := h.rank_of_get i
    have hj := h.rank_of_get j
    change (vs.get i).third = (vs.get j).third at hij
    rw [hij,hj] at hi
    exact Fin.ext (by omega)
  twoParents := fun i a b hEq => by
    have hne := (vs.get i).pivot_ne
    cases a <;> cases b <;> first | rfl | exact (hne hEq).elim | exact (hne hEq.symm).elim
  freshRank := fun i => by rw [h.rank_of_get]; omega
  rankInj := h.rank_inj_positive
  older := fun i b => by
    rw [h.rank_of_get]
    rcases h.earlier_label i.val i.isLt b with hm | ⟨j,hj,hjlt,heq⟩
    · change (vs.get i).pivot b ∈ seen at hm
      rw [introductionRank,ite_eq_right (h.excluded _ hm)]
      omega
    · change (vs.get ⟨j,hj⟩).third = (vs.get i).pivot b at heq
      rw [← heq,h.rank_of_get]
      change j + 1 < i.val + 1
      omega
  parentsEnrolled := fun i b => by
    rcases h.earlier_label i.val i.isLt b with hm | ⟨j,hj,_,heq⟩
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,heq⟩)
  pivotInHost := fun i =>
    h.face_in_host (vs.get i) (List.get_mem _ _) (vs.get i).pivot_in_face
  birthsInHost := by
    intro e he
    obtain ⟨⟨i,b⟩,_,he⟩ := Finset.mem_image.mp he
    rw [← he]
    exact h.face_in_host (vs.get i) (List.get_mem _ _) ((vs.get i).spoke_in_face b)
}

def VisitTrace.birthLog {host seed : Finset Edge} {seen : Finset ℕ}
    {visits : List PivotVisit} (h : VisitTrace host seen visits)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) :
    BirthLog (firstIntroductions seen visits).length :=
  h.first_legal.toBirthLog hCanon hSeed

end JSP960.BookJointSurvival

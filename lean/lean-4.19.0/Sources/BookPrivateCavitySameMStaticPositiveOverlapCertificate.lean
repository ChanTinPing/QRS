module


public import BookPrivateCavitySameMStaticPositiveEmbedding
public import BookPrivateCavitySameMStaticPositiveOverlapCells
public import BookPrivateCavitySameMStaticPositiveChordEdges
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM

variable {U V W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]

theorem positiveEmbedded_common_overlap_certificate
    (A : V→V→Bool) (f : U↪V) (g : W↪V) (E : Finset (U×U)) (F : Finset (W×W))
    (a : U→ℕ) (b : W→ℕ) (z : W) (hz : g z∈Finset.univ.map f) (hZero : b z=0)
    (hEord : ∀ e∈E,a e.1<a e.2) (hFord : ∀ e∈F,b e.1<b e.2)
    (hEdeg : ∀ u,(E.filter (fun e=>e.2=u)).card≤2)
    (hFdeg : ∀ w,(F.filter (fun e=>e.2=w)).card≤2)
    (hE : ∀ e∈E,A (f e.1) (f e.2)=true) (hF : ∀ e∈F,A (g e.1) (g e.2)=true) :
    let t := ((Finset.univ.map f) ∩ (Finset.univ.map g)).card
    ∃ H : Finset (V×V), ∃ r : V→ℕ,
      E.card+F.card-2*(t-1)≤H.card ∧
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) ∧
      ∀ e∈H, A e.1 e.2=true ∧ r e.1<r e.2 := by
  classical
  let Old := Finset.univ.map f
  let Right := Finset.univ.map g
  let E' := E.map (positiveEdgeEmbedding f)
  let F' := F.map (positiveEdgeEmbedding g)
  let H := E'∪positiveFreshAttach F' Old
  let a' := positiveEmbeddedRank f a
  let b' := positiveEmbeddedRank g b
  let B := 1+∑ u : U,a u
  have hA' : ∀ v∈Old,a' v<B := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
    change positiveEmbeddedRank f a (f u)<B
    rw [positiveEmbeddedRank_on]
    have hu := Finset.single_le_sum (s:=Finset.univ) (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ u)
    dsimp [B]
    omega
  have hEt (e : V×V) (he : e∈E') : e.1∈Old ∧ e.2∈Old := positiveEmbedded_inSupport f E e he
  have hFt (e : V×V) (he : e∈F') : e.1∈Right ∧ e.2∈Right := positiveEmbedded_inSupport g F e he
  have hEd := positiveEmbedded_indegree f E hEdeg
  have hFd := positiveEmbedded_indegree g F hFdeg
  have hEr := positiveEmbedded_order f E a hEord
  have hFr := positiveEmbedded_order g F b hFord
  have hz' : g z∈Old ∩ Right := Finset.mem_inter.mpr ⟨hz,Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
  have hFirst : ∀ e∈F',e.2≠g z := by
    intro e he h
    have hh := hFr e he
    rw [h,positiveEmbeddedRank_on,hZero] at hh
    omega
  have hCount := positiveAttach_intersection_capacity E' F' Old Right (g z) hz' hFirst hFd
    (fun e he=>(hEt e he).2) (fun e he=>(hFt e he).2)
  unfold E' F' at hCount
  simp only [Finset.card_map] at hCount
  refine ⟨H,combinedAttachRank Old B a' b',hCount,positiveAttach_combined_indegree E' F' Old
    (fun e he=>(hEt e he).2) hEd hFd,?_⟩
  intro e he
  refine ⟨?_,positiveAttach_preserves_rank E' F' Old B a' b' hEt hEr hFr hA' e he⟩
  rcases Finset.mem_union.mp he with he|he
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp he
    exact hE _ hr
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
    exact hF _ hr

section Physical
variable {X : Type*}

theorem staticLabelledAlternatingPath_adj {L : ℕ} (A : X→X→Bool)
    (hSym : ∀ x y,A x y=A y x) (f : staticLabelledAlternatingPath A L)
    (x y : PositivePathVertex L) (h : positivePathTemplateAdj x y) : A (f.1 x) (f.1 y)=true := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact False.elim h
    | inr y =>
      change alternatingPathSide y=x at h
      subst x
      exact f.2.2 y
  | inr x =>
    cases y with
    | inl y =>
      change alternatingPathSide x=y at h
      subst y
      rw [hSym]
      exact f.2.2 x
    | inr y =>
      change x.val+1=y.val ∨ y.val+1=x.val at h
      rcases h with h|h
      · let i : Fin L := ⟨x.val,by have := y.isLt; omega⟩
        have hx : i.castSucc=x := Fin.ext rfl
        have hy : i.succ=y := Fin.ext h
        rw [←hx,←hy]
        exact f.2.1 i
      · let i : Fin L := ⟨y.val,by have := x.isLt; omega⟩
        have hy : i.castSucc=y := Fin.ext rfl
        have hx : i.succ=x := Fin.ext h
        rw [hSym,←hx,←hy]
        exact f.2.1 i

end Physical

theorem staticActualPathJoint_overlap {X : Type*} [DecidableEq X] {L M : ℕ} (A : X→X→Bool)
    (hSym : ∀ x y,A x y=A y x)
    (f : staticLabelledAlternatingPath A L) (g : staticLabelledAlternatingPath A M)
    (a : PositivePathVertex L) (z : PositivePathVertex M)
    (hz : g.1 z∈Finset.univ.map f.1) :
    let t := ((Finset.univ.map f.1)∩(Finset.univ.map g.1)).card
    ∃ H : Finset (X×X), ∃ r : X→ℕ,
      (2*L+1)+(2*M+1)-2*(t-1)≤H.card ∧
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) ∧
      ∀ e∈H,A e.1 e.2=true ∧ r e.1<r e.2 := by
  classical
  have h := positiveEmbedded_common_overlap_certificate A f.1 g.1
    (orientedPositivePathEdges a) (orientedPositivePathEdges z) (positivePathRank a) (positivePathRank z) z hz
    (positivePathRank_at_start z) (fun e he=>(orientedPositivePathEdges_member a e he).2)
    (fun e he=>(orientedPositivePathEdges_member z e he).2)
    (orientedPositivePathEdges_indeg a) (orientedPositivePathEdges_indeg z)
    (fun e he=>staticLabelledAlternatingPath_adj A hSym f _ _ (orientedPositivePathEdges_member a e he).1)
    (fun e he=>staticLabelledAlternatingPath_adj A hSym g _ _ (orientedPositivePathEdges_member z e he).1)
  simpa only [orientedPositivePathEdges_card] using h

section Chord
variable {X : Type*} [Fintype X] [DecidableEq X]

def staticLabelledFreshChord_embedding {L : ℕ} {A : X→X→Bool}
    (f : staticLabelledAlternatingFreshChord A L) : PositiveChordVertex L↪X :=
  ⟨fun x=>match x with | .inl x=>f.1.1 x | .inr _=>f.2.1, by
    intro x y h
    have hFresh := ((staticLabelledAlternatingFreshChord_mem A f.1 f.2.1).mp f.2.2).1
    cases x <;> cases y
    · exact congrArg Sum.inl (f.1.1.injective h)
    · exact False.elim (hFresh _ h.symm)
    · exact False.elim (hFresh _ h)
    · congr⟩


theorem staticLabelledFreshChord_edge_condition {L : ℕ} {A : X→X→Bool}
    (hSym : ∀ x y,A x y=A y x) (f : staticLabelledAlternatingFreshChord A L)
    (both : Bool) (x y : PositiveChordVertex L) (h : positiveChordTemplateAdj both x y) :
    A (staticLabelledFreshChord_embedding f x) (staticLabelledFreshChord_embedding f y)=true := by
  have hF := (staticLabelledAlternatingFreshChord_mem A f.1 f.2.1).mp f.2.2
  cases x with
  | inl x =>
    cases y with
    | inl y => exact staticLabelledAlternatingPath_adj A hSym f.1 x y h
    | inr y =>
      change x=Sum.inr 0 ∨ both=true ∧ x=Sum.inr (Fin.last L) at h
      rcases h with h|⟨_,h⟩
      · subst x; exact hF.2.1
      · subst x; exact hF.2.2
  | inr x =>
    cases y with
    | inr y => exact False.elim h
    | inl y =>
      rw [hSym]
      change y=Sum.inr 0 ∨ both=true ∧ y=Sum.inr (Fin.last L) at h
      rcases h with h|⟨_,h⟩
      · subst y; exact hF.2.1
      · subst y; exact hF.2.2

theorem staticActualChordJoint_overlap {L M : ℕ} (hL : 0<L) (hM : 0<M)
    (A : X→X→Bool) (hSym : ∀ x y,A x y=A y x)
    (f : staticLabelledAlternatingFreshChord A L) (g : staticLabelledAlternatingFreshChord A M)
    (z : PositiveChordVertex M)
    (hz : staticLabelledFreshChord_embedding g z∈Finset.univ.map (staticLabelledFreshChord_embedding f)) :
    let f' := staticLabelledFreshChord_embedding f
    let g' := staticLabelledFreshChord_embedding g
    let t := ((Finset.univ.map f')∩(Finset.univ.map g')).card
    ∃ H : Finset (X×X), ∃ r : X→ℕ,
      (2*L+3)+(2*M+3)-2*(t-1)-(if chordRankKeepLast z then 0 else 1)≤H.card ∧
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) ∧
      ∀ e∈H,A e.1 e.2=true ∧ r e.1<r e.2 := by
  classical
  let a : PositiveChordVertex L := .inl (.inl false)
  have h := positiveEmbedded_common_overlap_certificate A (staticLabelledFreshChord_embedding f)
    (staticLabelledFreshChord_embedding g) (orientedPositiveChordEdges a) (orientedPositiveChordEdges z)
    (positiveChordRank a) (positiveChordRank z) z hz (positiveChordRank_start z)
    (fun e he=>(orientedPositiveChordEdges_member a e he).2)
    (fun e he=>(orientedPositiveChordEdges_member z e he).2)
    (orientedPositiveChordEdges_indeg a) (orientedPositiveChordEdges_indeg z)
    (fun e he=>staticLabelledFreshChord_edge_condition hSym f _ _ _ (orientedPositiveChordEdges_member a e he).1)
    (fun e he=>staticLabelledFreshChord_edge_condition hSym g _ _ _ (orientedPositiveChordEdges_member z e he).1)
  dsimp only at h ⊢
  rw [orientedPositiveChordEdges_card hL,orientedPositiveChordEdges_card hM] at h
  obtain ⟨H,r,hH,hRest⟩ := h
  refine ⟨H,r,?_,hRest⟩
  change (2*L+1+(if true then 2 else 1))+(2*M+1+(if chordRankKeepLast z then 2 else 1))-_≤_ at hH
  by_cases hz' : chordRankKeepLast z=true <;> simp [hz'] at hH ⊢ <;> omega

end Chord

end JSP960.BookPrivateCavity.SameM


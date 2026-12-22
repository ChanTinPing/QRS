module


public import BookPrivateCavitySameMStaticPositiveActualRosters
public import BookPrivateCavitySameMStaticPositiveJointTest
public import BookPrivateCavitySameMStaticExactPositiveCells
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

omit [Fintype V] in
theorem weightedPositivePath_pair_overlap (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) {L : ℕ}
    (E : @ExactPositiveOverlapChart (PositivePathVertex L) (PositivePathVertex L))
    (p : ExactPositiveOverlapCell (V:=V) E) (he : E.1.Nonempty) (q : ℝ)
    (hT4 : ∀ H : Finset (V×V), (2*L+1)*2-2*(E.1.card-1)≤H.card → H.card≤(2*L+1)*2 →
      (∃ rank : V→ℕ,∀ e∈H,rank e.1<rank e.2) →
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
      weightedTest P (fun x=>positiveHostHit (A x) H)≤q) :
    weightedTest P (fun x=>positivePathEmbeddingBool (A x) L p.1.1.1 &&
      positivePathEmbeddingBool (A x) L p.1.1.2)≤q := by
  classical
  let f := p.1.1.1
  let g := p.1.1.2
  let a : PositivePathVertex L := .inl false
  obtain ⟨z,hz⟩ := he
  obtain ⟨y,hy⟩ := (p.2 z).mpr hz
  have hg : g z∈Finset.univ.map f := Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩
  let F := orientedPositivePathEdges a
  let G := orientedPositivePathEdges z
  obtain ⟨H,r,hc,hd,hr,hsub⟩ := deterministic_positive_overlap_certificate f g F G (positivePathRank a)
    (positivePathRank z) z hg (positivePathRank_at_start z)
    (fun e he=>(orientedPositivePathEdges_member a e he).2) (fun e he=>(orientedPositivePathEdges_member z e he).2)
    (orientedPositivePathEdges_indeg a) (orientedPositivePathEdges_indeg z)
  have hExact : ((Finset.univ.map f) ∩ (Finset.univ.map g)).card=E.1.card :=
    exactPositiveOverlapCell_intersection_card E p
  rw [show F.card=2*L+1 from orientedPositivePathEdges_card a,
    show G.card=2*L+1 from orientedPositivePathEdges_card z,hExact,←two_mul,mul_comm (2:ℕ) (2*L+1)] at hc
  have hCap : H.card≤(2*L+1)*2 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map,Finset.card_map]
    dsimp [F,G]
    rw [orientedPositivePathEdges_card,orientedPositivePathEdges_card]; omega
  refine (weightedTest_mono P hP _ (fun x=>positiveHostHit (A x) H) ?_).trans (hT4 H hc hCap ⟨r,hr⟩ hd)
  intro x hx
  obtain ⟨hf,hg'⟩ := Bool.and_eq_true_iff.mp hx
  let f' : staticLabelledAlternatingPath (A x) L := ⟨f,by simpa only [positivePathEmbeddingBool,decide_eq_true_eq] using! hf⟩
  let g' : staticLabelledAlternatingPath (A x) L := ⟨g,by simpa only [positivePathEmbeddingBool,decide_eq_true_eq] using! hg'⟩
  simp only [positiveHostHit,decide_eq_true_eq]
  intro e hE
  rcases Finset.mem_union.mp (hsub hE) with hf|hg
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
    exact staticLabelledAlternatingPath_adj (A x) (hSym x) f' _ _ (orientedPositivePathEdges_member a u hu).1
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hg
    exact staticLabelledAlternatingPath_adj (A x) (hSym x) g' _ _ (orientedPositivePathEdges_member z u hu).1

theorem weightedPositiveChord_pair_overlap (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) {L : ℕ} (hL : 0<L)
    (E : @ExactPositiveOverlapChart (PositiveChordVertex L) (PositiveChordVertex L))
    (p : ExactPositiveOverlapCell (V:=V) E) (he : E.1.Nonempty) (q : ℝ)
    (hT4 : ∀ H : Finset (V×V), (2*L+3)*2-2*(E.1.card-1)-1≤H.card → H.card≤(2*L+3)*2 →
      (∃ rank : V→ℕ,∀ e∈H,rank e.1<rank e.2) →
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
      weightedTest P (fun x=>positiveHostHit (A x) H)≤q) :
    weightedTest P (fun x=>positiveChordEmbeddingBool (A x) L p.1.1.1 &&
      positiveChordEmbeddingBool (A x) L p.1.1.2)≤q := by
  classical
  let f := p.1.1.1
  let g := p.1.1.2
  let a : PositiveChordVertex L := .inl (.inl false)
  obtain ⟨z,hz⟩ := he
  obtain ⟨y,hy⟩ := (p.2 z).mpr hz
  have hg : g z∈Finset.univ.map f := Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩
  let F := orientedPositiveChordEdges a
  let G := orientedPositiveChordEdges z
  obtain ⟨H,r,hc,hd,hr,hsub⟩ := deterministic_positive_overlap_certificate f g F G (positiveChordRank a)
    (positiveChordRank z) z hg (positiveChordRank_start z)
    (fun e he=>(orientedPositiveChordEdges_member a e he).2) (fun e he=>(orientedPositiveChordEdges_member z e he).2)
    (orientedPositiveChordEdges_indeg a) (orientedPositiveChordEdges_indeg z)
  have hExact : ((Finset.univ.map f) ∩ (Finset.univ.map g)).card=E.1.card :=
    exactPositiveOverlapCell_intersection_card E p
  rw [show F.card=2*L+3 by
    rw [orientedPositiveChordEdges_card hL]
    change 2*L+1+2=_
    omega,orientedPositiveChordEdges_card hL z,hExact] at hc
  have hc' : (2*L+3)*2-2*(E.1.card-1)-1≤H.card := by
    cases h : chordRankKeepLast z <;> simp [h] at hc <;> omega
  have hCap : H.card≤(2*L+3)*2 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map,Finset.card_map]
    dsimp [F,G]
    rw [orientedPositiveChordEdges_card hL,orientedPositiveChordEdges_card hL]
    cases h : chordRankKeepLast z <;> simp [chordRankKeepLast,a] <;> omega
  refine (weightedTest_mono P hP _ (fun x=>positiveHostHit (A x) H) ?_).trans (hT4 H hc' hCap ⟨r,hr⟩ hd)
  intro x hx
  obtain ⟨hf,hg'⟩ := Bool.and_eq_true_iff.mp hx
  let Fq : {j : PositiveChordVertex L↪V // positiveChordEmbeddingQuery (A x) L j} :=
    ⟨f,by simpa only [positiveChordEmbeddingBool,decide_eq_true_eq] using hf⟩
  let Gq : {j : PositiveChordVertex L↪V // positiveChordEmbeddingQuery (A x) L j} :=
    ⟨g,by simpa only [positiveChordEmbeddingBool,decide_eq_true_eq] using hg'⟩
  let equiv := positiveChordQuery_equiv_fresh (A x) L
  have hf' : staticLabelledFreshChord_embedding (equiv Fq)=f :=
    congrArg Subtype.val (equiv.left_inv Fq)
  have hg' : staticLabelledFreshChord_embedding (equiv Gq)=g :=
    congrArg Subtype.val (equiv.left_inv Gq)
  simp only [positiveHostHit,decide_eq_true_eq]
  intro e hE
  rcases Finset.mem_union.mp (hsub hE) with hf|hg
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
    change A x (f u.1) (f u.2)=true
    rw [←hf']
    exact staticLabelledFreshChord_edge_condition (hSym x) (equiv Fq) _ _ _ (orientedPositiveChordEdges_member a u hu).1
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hg
    change A x (g u.1) (g u.2)=true
    rw [←hg']
    exact staticLabelledFreshChord_edge_condition (hSym x) (equiv Gq) _ _ _ (orientedPositiveChordEdges_member z u hu).1

end JSP960.BookPrivateCavity.SameM


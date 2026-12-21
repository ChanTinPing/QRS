module


public import BookPrivateCavitySameMStaticPositiveJointTest
public import BookPrivateCavitySameMStaticExactPositiveCells
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {U W V : Type*} [Fintype U] [Fintype W] [DecidableEq W] [DecidableEq V]

omit [DecidableEq W] [DecidableEq V] in
theorem positiveEmbedding_disjoint_from_chart (f : U↪V) (g : W↪V)
    (h : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
    Disjoint (Finset.univ.map f) (Finset.univ.map g) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hv
  obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hv'
  have hh : g z∈Set.range f := ⟨u,hu.trans hz.symm⟩
  apply h
  exact ⟨z,by simpa [exactPositiveOverlapChart] using hh⟩

theorem positiveEmbedded_disjoint_union_card_rank [DecidableEq U]
    (f : U↪V) (g : W↪V) (E : Finset (U×U)) (F : Finset (W×W))
    (h : ¬(exactPositiveOverlapChart f g).1.Nonempty)
    (a : U→ℕ) (b : W→ℕ)
    (hEord : ∀ e∈E,a e.1<a e.2) (hFord : ∀ e∈F,b e.1<b e.2)
    (hEdeg : ∀ u,(E.filter (fun e=>e.2=u)).card≤2) (hFdeg : ∀ u,(F.filter (fun e=>e.2=u)).card≤2) :
    let H := (E.map (positiveEdgeEmbedding f))∪(F.map (positiveEdgeEmbedding g))
    H.card=E.card+F.card ∧ (∀ v,(H.filter (fun e=>e.2=v)).card≤2) ∧
      ∃ r : V→ℕ,∀ e∈H,r e.1<r e.2 := by
  classical
  let O := Finset.univ.map f
  let Q := Finset.univ.map g
  let E' := E.map (positiveEdgeEmbedding f)
  let F' := F.map (positiveEdgeEmbedding g)
  let a' := positiveEmbeddedRank f a
  let b' := positiveEmbeddedRank g b
  let R := 1+∑ u : U,a u
  have hD : Disjoint O Q := positiveEmbedding_disjoint_from_chart f g h
  have hEs (e : V×V) (he : e∈E') : e.1∈O ∧ e.2∈O := positiveEmbedded_inSupport f E e he
  have hFs (e : V×V) (he : e∈F') : e.1∈Q ∧ e.2∈Q := positiveEmbedded_inSupport g F e he
  have hOld : ∀ v∈O,a' v<R := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
    change positiveEmbeddedRank f a (f u)<R
    rw [positiveEmbeddedRank_on]
    have hu := Finset.single_le_sum (s:=Finset.univ) (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ u)
    dsimp [R]
    omega
  have hKeep : positiveFreshAttach F' O=F' := by
    ext e
    constructor
    · exact fun he=>(Finset.mem_filter.mp he).1
    · intro he
      exact Finset.mem_filter.mpr ⟨he,fun hO=>Finset.disjoint_left.mp hD hO (hFs e he).2⟩
  change (E'∪F').card=E.card+F.card ∧ _ ∧ _
  have hDis : Disjoint E' F' := Finset.disjoint_left.mpr
    (fun e he hf=>Finset.disjoint_left.mp hD (hEs e he).2 (hFs e hf).2)
  refine ⟨by rw [Finset.card_union_of_disjoint hDis]; simp [E',F'],?_,?_⟩
  · change ∀ v,((E'∪F').filter (fun e=>e.2=v)).card≤2
    rw [←hKeep]
    exact positiveAttach_combined_indegree E' F' O (fun e he=>(hEs e he).2)
      (positiveEmbedded_indegree f E hEdeg) (positiveEmbedded_indegree g F hFdeg)
  · refine ⟨combinedAttachRank O R a' b',?_⟩
    change ∀ e∈E'∪F',combinedAttachRank O R a' b' e.1<combinedAttachRank O R a' b' e.2
    rw [←hKeep]
    exact positiveAttach_preserves_rank E' F' O R a' b' hEs (positiveEmbedded_order f E a hEord)
      (positiveEmbedded_order g F b hFord) hOld

end JSP960.BookPrivateCavity.SameM


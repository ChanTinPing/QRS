module


public import BookPrivateCavitySameMStaticPositivePathEdges
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM

variable {U V : Type*}

def positiveEdgeEmbedding (f : U↪V) : (U×U)↪(V×V) :=
  ⟨fun e=>(f e.1,f e.2),fun _ _ h=>Prod.ext (f.injective (congrArg Prod.fst h))
    (f.injective (congrArg Prod.snd h))⟩

noncomputable def positiveEmbeddedRank (f : U↪V) (r : U→ℕ) (v : V) : ℕ := by
  classical
  exact if h : v∈Set.range f then r (Classical.choose h) else 0

theorem positiveEmbeddedRank_on (f : U↪V) (r : U→ℕ) (u : U) :
    positiveEmbeddedRank f r (f u)=r u := by
  classical
  have hx : f u∈Set.range f := ⟨u,rfl⟩
  unfold positiveEmbeddedRank
  rw [dite_eq_left hx]
  exact congrArg r (f.injective (Classical.choose_spec hx))

theorem positiveEmbedded_inSupport [Fintype U] (f : U↪V) (F : Finset (U×U)) (e : V×V)
    (he : e∈F.map (positiveEdgeEmbedding f)) :
    e.1∈Finset.univ.map f ∧ e.2∈Finset.univ.map f := by
  obtain ⟨r,_,hr⟩ := Finset.mem_map.mp he
  rw [←hr]
  exact ⟨Finset.mem_map.mpr ⟨r.1,Finset.mem_univ _,rfl⟩,Finset.mem_map.mpr ⟨r.2,Finset.mem_univ _,rfl⟩⟩

theorem positiveEmbedded_indegree [DecidableEq U] [DecidableEq V] (f : U↪V) (F : Finset (U×U))
    (hF : ∀ u,(F.filter (fun e=>e.2=u)).card≤2) (v : V) :
    ((F.map (positiveEdgeEmbedding f)).filter (fun e=>e.2=v)).card≤2 := by
  classical
  by_cases hv : v∈Set.range f
  · obtain ⟨u,rfl⟩ := hv
    have hEq : ((F.map (positiveEdgeEmbedding f)).filter (fun e=>e.2=f u))=
         (F.filter (fun e=>e.2=u)).map (positiveEdgeEmbedding f) := by
      ext e
      simp only [Finset.mem_map,Finset.mem_filter]
      constructor
      · rintro ⟨⟨r,hr,her⟩,hu⟩
        refine ⟨r,⟨hr,f.injective ?_⟩,her⟩
        exact (congrArg Prod.snd her).trans hu
      · rintro ⟨r,⟨hr,hu⟩,her⟩
        exact ⟨⟨r,hr,her⟩,(congrArg Prod.snd her).symm.trans (congrArg f hu)⟩
    rw [hEq,Finset.card_map]
    exact hF u
  · have hEmpty : ((F.map (positiveEdgeEmbedding f)).filter (fun e=>e.2=v))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hF,hu⟩ := Finset.mem_filter.mp he
      obtain ⟨r,_,hr⟩ := Finset.mem_map.mp hF
      exact hv ⟨r.2,(congrArg Prod.snd hr).trans hu⟩
    rw [hEmpty,Finset.card_empty]
    decide

theorem positiveEmbedded_order (f : U↪V) (F : Finset (U×U)) (r : U→ℕ)
    (hF : ∀ e∈F,r e.1<r e.2) (p : V×V) (hp : p∈F.map (positiveEdgeEmbedding f)) :
    positiveEmbeddedRank f r p.1 < positiveEmbeddedRank f r p.2 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  change positiveEmbeddedRank f r (f q.1)<positiveEmbeddedRank f r (f q.2)
  rw [positiveEmbeddedRank_on,positiveEmbeddedRank_on]
  exact hF q hq

end JSP960.BookPrivateCavity.SameM


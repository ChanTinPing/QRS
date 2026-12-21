module

public import CriticalQueryPhysicalUniformRank
@[expose] public section

/-! Single- and double-hit probabilities for literal, physically
shuffled birth indices. The observed old-label endpoint may be any
adaptively chosen label fixed by the fine prefix. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def orderedRankHits (m : ℕ) (i : Fin m) (D : Finset V) (w : Path (Option V) m) : Prop :=
  ∃ z∈D,pathEquiv (Option V) m w i=some z

def restrictRankTarget (B D : Finset V) : Finset ↥B :=
  univ.filter (fun x=>x.val∈D)

omit [Fintype V] in
theorem restrict_rank_target_card (B D : Finset V) :
    (restrictRankTarget B D).card=(B∩D).card := by
  let e : ↥B↪V := ⟨Subtype.val,Subtype.val_injective⟩
  have h : (restrictRankTarget B D).map e=B∩D := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,h⟩:=mem_map.mp hx
      change v.val=x at h
      rw [←h]
      exact mem_inter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
    · intro hx
      obtain ⟨hX,hY⟩:=mem_inter.mp hx
      exact mem_map.mpr ⟨⟨x,hX⟩,mem_filter.mpr ⟨mem_univ _,hY⟩,rfl⟩
  exact (card_map e).symm.trans (congrArg Finset.card h)

omit [Fintype V] in
theorem ordinal_injection_target_iff (B D : Finset V) (m : ℕ) (i : Fin m) (a : Fin m↪↥B) :
    orderedRankHits m i D (injectedRankTape B m a) ↔ a i∈restrictRankTarget B D := by
  unfold orderedRankHits injectedRankTape restrictRankTarget
  simp only [Equiv.apply_symm_apply,Option.some.injEq,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨z,hz,hE⟩:=h
    exact hE.symm ▸ hz
  · intro h
    exact ⟨(a i).val,h,rfl⟩

theorem physical_ordered_rank_hits_exact (B D : Finset V) (m : ℕ) (h : m≤B.card)
    [Fintype (Fin m↪↥B)] (i : Fin m) :
    probability (trueUniformOrderedDraw m B h) (orderedRankHits m i D)=((B∩D).card:ℝ)/B.card := by
  classical
  letI := physical_rank_injection_nonempty B m h
  letI : Nonempty ↥B := ⟨(Classical.choice (physical_rank_injection_nonempty B m h)) i⟩
  rw [physical_ordered_row_is_uniform_injection B m h,probability_push_iff]
  have he : (fun a=>orderedRankHits m i D (injectedRankTape B m a))=
      (fun a=>a i∈restrictRankTarget B D) := by
    funext a
    exact propext (ordinal_injection_target_iff B D m i a)
  rw [he,true_ordered_rank_hit,restrict_rank_target_card,Fintype.card_coe]

theorem physical_same_rank_two_hits_exact (B D E : Finset V) (m : ℕ) (h : m≤B.card)
    [Fintype (Fin m↪↥B)] (i : Fin m) :
    probability (trueUniformOrderedDraw m B h)
      (fun w=>orderedRankHits m i D w ∧ orderedRankHits m i E w)=
      ((B∩(D∩E)).card:ℝ)/B.card := by
  have he :
      (fun w=>orderedRankHits m i D w ∧ orderedRankHits m i E w)=orderedRankHits m i (D∩E) := by
    funext w
    apply propext
    constructor
    · rintro ⟨⟨x,hx,hX⟩,y,hy,hY⟩
      have hh : x=y := Option.some.inj (hX.symm.trans hY)
      exact ⟨x,mem_inter.mpr ⟨hx,hh.symm ▸ hy⟩,hX⟩
    · rintro ⟨x,hx,hX⟩
      exact ⟨⟨x,(mem_inter.mp hx).1,hX⟩,⟨x,(mem_inter.mp hx).2,hX⟩⟩
  rw [he,physical_ordered_rank_hits_exact]

theorem physical_distinct_rank_two_hits_upper (B D E : Finset V) (m : ℕ) (h : m≤B.card)
    [Fintype (Fin m↪↥B)] [Fintype (OrderedDistinct ↥B)]
    (i j : Fin m) (hij : i≠j) :
    probability (trueUniformOrderedDraw m B h)
      (fun w=>orderedRankHits m i D w ∧ orderedRankHits m j E w)≤
      ((B∩D).card:ℝ)*((B∩E).card:ℝ)/((B.card*(B.card-1):ℕ):ℝ) := by
  classical
  letI := physical_rank_injection_nonempty B m h
  let g := Classical.choice (physical_rank_injection_nonempty B m h)
  letI : Nonempty (OrderedDistinct ↥B) := ⟨orderedReadPair i j hij g⟩
  rw [physical_ordered_row_is_uniform_injection B m h,probability_push_iff]
  have he : (fun a=>orderedRankHits m i D (injectedRankTape B m a) ∧
    orderedRankHits m j E (injectedRankTape B m a))=
      (fun a=>a i∈restrictRankTarget B D ∧ a j∈restrictRankTarget B E) := by
    funext a
    exact propext (and_congr (ordinal_injection_target_iff B D m i a) (ordinal_injection_target_iff B E m j a))
  rw [he]
  simpa only [restrict_rank_target_card,Fintype.card_coe] using
    true_distinct_ordered_rank_two_hits i j hij (restrictRankTarget B D) (restrictRankTarget B E)

#print axioms physical_same_rank_two_hits_exact
#print axioms physical_distinct_rank_two_hits_upper
end
end JSP960.CriticalQuery.FixedSample


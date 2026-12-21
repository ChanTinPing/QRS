module

public import CriticalQueryActualKeptRouteCert
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)}
variable {tip v : ↥(actualOrdinalHull A S)} {m : ℕ}

theorem ActualHullSegment.long_path_kept_eq_tip
    (s : ActualHullSegment (hA:=hA) tip) (hLong : m<s.ordinalList.length)
    (hMem : v∈tip::s.tail) (hAnch : v≠s.anchor) (hKeep : v∈actualKeptOrdinalHull A hA S m) :
    v=tip := by
  classical
  rcases List.mem_cons.mp hMem with h | h
  · exact h
  have hv : v∉actualOrdinalHullSpecial A hA S := by
    intro hS
    exact hAnch (reduced_chain_interior_only_special_is_tip _ _ _ _ _ s.path _ h hS)
  rcases (mem_filter.mp hKeep).2 with hV|⟨i,u,hShort,hU⟩
  · exact (hv hV).elim
  · have hA' : v≠u.anchor := fun he=>hv (he.symm ▸ special_at_reduced_tip _ _ _ _ _ u.path)
    by_cases hI : tip=i
    · subst i
      have hLen := s.length_eq u
      omega
    · exact (s.disjoint u hI v hMem hU hAnch hA').elim

def ActualKeptSourceGood
    (x : ↥(actualKeptOrdinalHull A hA S m))
    (src : ReducedStencilSource A actualKeptOrdinalRank x) : Prop :=
  (match src with | .mixed s _ _ => s=m | _ => True) ∧
    ((∀ k,src.touches k→actualKeptOrdinalRank x=k) ∨
    ∃ seg : ActualHullSegment (hA:=hA) x.val,
      m<seg.ordinalList.length ∧
      ∀ k,src.touches k→∃ a∈x.val::seg.tail,a≠seg.anchor ∧ a.val.val=k)

theorem exists_certified_actual_kept_source
    (x : ↥(actualKeptOrdinalHull A hA S m)) :
    ∃ src : ReducedStencilSource A actualKeptOrdinalRank x,ActualKeptSourceGood x src := by
  classical
  let a := x.val
  let pa := actualOrdinalHullParent A hA S
  by_cases ha : a∈actualOrdinalHullSpecial A hA S
  · cases hP : pa a with
    | none =>
      exact ⟨.root (actual_ordinal_hull_parent_none A hA S a hP),⟨True.intro,Or.inl (fun _ h=>h)⟩⟩
    | some b =>
      let seg := actual_hull_reduced_segment (hA:=hA) a b ha hP
      by_cases hs : seg.ordinalList.length≤m
      · have hb := entire_short_path_retained seg m hs b
          (List.mem_cons_of_mem _ (until_special_head_member _ _ seg.path))
        have hB := (actual_ordinal_hull_parent_agrees A hA S a b).mp hP
        exact ⟨.short ⟨b,hb⟩ (hA.2 _ _ hB) hB,⟨True.intro,Or.inl (fun _ h=>h)⟩⟩
      · have hh : m+1≤seg.ordinalList.length := by omega
        let path := ordinal_mixed_suffix_of_tip_first A hA m seg.ordinalList hh
          (actual_hull_segment_is_parent_chain seg)
        refine ⟨.mixed m path (actual_mixed_suffix_tip_exact seg m hh),⟨rfl,Or.inr ⟨seg,by omega,?_⟩⟩⟩
        rintro k ⟨j,hj⟩
        obtain ⟨b,hb,hBA,he⟩ := seg.mixed_read_routed m hh j
        exact ⟨b,hb,hBA,he.trans hj⟩
  · obtain ⟨b,hb,hP⟩:=actual_retained_non_special_has_short_parent m a x.property ha
    have hB := (actual_ordinal_hull_parent_agrees A hA S a b).mp hP
    exact ⟨.short ⟨b,hb⟩ (hA.2 _ _ hB) hB,⟨True.intro,Or.inl (fun _ h=>h)⟩⟩

def certifiedActualKeptSource (x : ↥(actualKeptOrdinalHull A hA S m)) :
    ReducedStencilSource A actualKeptOrdinalRank x :=
  Classical.choose (exists_certified_actual_kept_source x)

theorem certified_actual_source_routes (x : ↥(actualKeptOrdinalHull A hA S m)) :
    ActualKeptSourceGood x (certifiedActualKeptSource x) :=
  Classical.choose_spec (exists_certified_actual_kept_source x)

theorem actual_certified_sources_disjoint
    (x y : ↥(actualKeptOrdinalHull A hA S m)) (k : ℕ)
    (hx : (certifiedActualKeptSource x).touches k) (hy : (certifiedActualKeptSource y).touches k) :
    x=y := by
  have hI : Function.Injective (fun z : ↥(actualOrdinalHull A S)=>z.val.val) :=
    fun _ _ e=>Subtype.ext (Fin.ext e)
  have aux (a b : ↥(actualKeptOrdinalHull A hA S m)) (seg : ActualHullSegment (hA:=hA) a.val)
      (hL : m<seg.ordinalList.length) (hOne : b.val.val.val=k)
      (z : ↥(actualOrdinalHull A S)) (hz : z∈a.val::seg.tail) (ha : z≠seg.anchor) (he : z.val.val=k) :
      a=b := by
    have he' := hI (he.trans hOne.symm)
    subst z
    exact Subtype.ext (seg.long_path_kept_eq_tip hL hz ha b.property).symm
  rcases (certified_actual_source_routes x).2 with hX|⟨s,hS,hX⟩ <;>
    rcases (certified_actual_source_routes y).2 with hY|⟨t,hT,hY⟩
  · exact actual_kept_ordinal_rank_injective ((hX _ hx).trans (hY _ hy).symm)
  · obtain ⟨z,hz,ha,he⟩:=hY k hy
    exact (aux y x t hT (hX k hx) z hz ha he).symm
  · obtain ⟨z,hz,ha,he⟩:=hX k hx
    exact aux x y s hS (hY k hy) z hz ha he
  · obtain ⟨z,hz,ha,he⟩:=hX k hx
    obtain ⟨w,hw,haw,hew⟩:=hY k hy
    have hw' := hI (hew.trans he.symm)
    subst w
    by_contra hn
    exact s.disjoint t (fun h=>hn (Subtype.ext h)) z hz hw ha haw

#print axioms actual_certified_sources_disjoint
end
end JSP960.CriticalQuery.FixedSample

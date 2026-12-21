module

public import CriticalQueryActualOrdinalHullSegments
public import CriticalQueryReducedStencilSources
@[expose] public section

/-! Keep all special nodes and all vertices on genuinely short
compressed paths. Each kept node has the actual short parent, an
actual root, or an incoming spectrally mixable suffix. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem actual_ordinal_hull_parent_none (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (S : Finset (Fin A.known)) (x : ↥(actualOrdinalHull A S))
    (hx : actualOrdinalHullParent A hA S x=none) : A.parent x.val.val=none := by
  cases h : A.parent x.val.val with
  | none => rfl
  | some k =>
    let y : Fin A.known := ⟨k,(hA.2 _ _ h).trans x.val.isLt⟩
    have hY : ordinalParentOnRoster A x.val=some y := (ordinal_roster_parent_exact _ hA _ _).mpr h
    have hy : y∈actualOrdinalHull A S :=
      ancestor_hull_parent_closed (ordinalParentOnRoster A) Fin.val (ordinal_roster_parent_lower _ hA)
        A.known S (fun v _=>v.isLt.le) x.val y x.property hY
    have hP : actualOrdinalHullParent A hA S x=some ⟨y,hy⟩ :=
      (actual_ordinal_hull_parent_agrees _ hA _ x ⟨y,hy⟩).mpr h
    rw [hx] at hP
    cases hP

theorem until_special_head_member {T : Type*} (pa : T→Option T) (sp : T→Prop)
    {x y : T} {tail : List T} (h : UntilSpecial pa sp x tail y) : x∈tail := by
  cases h <;> exact List.mem_cons_self

theorem until_special_inner_parent_in_path {T : Type*} (pa : T→Option T) (sp : T→Prop)
    {x y : T} {tail : List T} (h : UntilSpecial pa sp x tail y) (w : T)
    (hw : w∈tail) (hne : w≠y) : ∃ p∈tail,pa w=some p := by
  induction h with
  | stop x hX => exact (hne (List.mem_singleton.mp hw)).elim
  | more x p t y hNo hp hT ih =>
    rcases List.mem_cons.mp hw with rfl|ht
    · exact ⟨p,List.mem_cons_of_mem _ (until_special_head_member pa sp hT),hp⟩
    · obtain ⟨q,hq,hP⟩:=ih ht hne
      exact ⟨q,List.mem_cons_of_mem _ hq,hP⟩

def actualKeptOrdinalHull (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (S : Finset (Fin A.known)) (short : ℕ) : Finset ↥(actualOrdinalHull A S) := by
  classical
  exact univ.filter (fun x=>x∈actualOrdinalHullSpecial A hA S ∨
    ∃ (tip : ↥(actualOrdinalHull A S)) (seg : ActualHullSegment (hA:=hA) tip),
      seg.ordinalList.length≤short ∧ x∈tip::seg.tail)

theorem entire_short_path_retained {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {S : Finset (Fin A.known)} {tip : ↥(actualOrdinalHull A S)}
    (seg : ActualHullSegment (hA:=hA) tip) (short : ℕ) (hs : seg.ordinalList.length≤short)
    (x : ↥(actualOrdinalHull A S)) (hx : x∈tip::seg.tail) :
    x∈actualKeptOrdinalHull A hA S short := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨tip,seg,hs,hx⟩⟩

theorem actual_retained_non_special_has_short_parent
    {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} (short : ℕ)
    (x : ↥(actualOrdinalHull A S)) (hX : x∈actualKeptOrdinalHull A hA S short)
    (hSp : x∉actualOrdinalHullSpecial A hA S) :
    ∃ p∈actualKeptOrdinalHull A hA S short,actualOrdinalHullParent A hA S x=some p := by
  classical
  have H := (mem_filter.mp hX).2
  rcases H with h|⟨tip,seg,hs,hx⟩
  · exact (hSp h).elim
  · have hTip : x≠tip := fun hh=>hSp (hh.symm ▸ seg.tipSpecial)
    have hAnc : x≠seg.anchor := fun hh=>hSp (hh.symm ▸ special_at_reduced_tip _ _ _ _ _ seg.path)
    obtain ⟨p,hp,hpa⟩:=until_special_inner_parent_in_path _ _ seg.path x
      ((List.mem_cons.mp hx).resolve_left hTip) hAnc
    exact ⟨p,entire_short_path_retained seg short hs p (List.mem_cons_of_mem _ hp),hpa⟩

def actualKeptOrdinalRank {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {S : Finset (Fin A.known)} {short : ℕ}
    (x : ↥(actualKeptOrdinalHull A hA S short)) : ℕ :=
  x.val.val.val

theorem actual_kept_ordinal_rank_injective {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {S : Finset (Fin A.known)} {short : ℕ} :
    Function.Injective (actualKeptOrdinalRank (A:=A) (hA:=hA) (S:=S) (short:=short)) :=
  fun _ _ e=>Subtype.ext (Subtype.ext (Fin.ext e))

theorem actual_mixed_suffix_tip_exact {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {S : Finset (Fin A.known)} {tip : ↥(actualOrdinalHull A S)}
    (seg : ActualHullSegment (hA:=hA) tip) (s : ℕ) (hs : s+1≤seg.ordinalList.length) :
    (ordinal_mixed_suffix_of_tip_first A hA s seg.ordinalList hs (actual_hull_segment_is_parent_chain seg)).vertex
      (Fin.last s)=tip.val.val := by
  unfold ordinal_mixed_suffix_of_tip_first ordinal_chain_of_increasing_parent_list
  simp only
  let t := seg.ordinalList.take (s+1)
  have hl : t.length=s+1 := by simp [t,List.length_take,Nat.min_eq_left hs]
  have hIdx : s<t.reverse.length := by simp only [List.length_reverse,hl]; omega
  change t.reverse[s]'hIdx=_
  rw [List.getElem_reverse]
  have hi : t.length-1-s=0 := by omega
  simp only [hi]
  unfold t ActualHullSegment.ordinalList
  rw [List.getElem_take]
  rfl

def actual_kept_source {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {S : Finset (Fin A.known)} (short : ℕ) (x : ↥(actualKeptOrdinalHull A hA S short)) :
    ReducedStencilSource A actualKeptOrdinalRank x := by
  classical
  let v := x.val
  let pa := actualOrdinalHullParent A hA S
  by_cases hx : v∈actualOrdinalHullSpecial A hA S
  · cases hP : pa v with
    | none =>
      exact .root (actual_ordinal_hull_parent_none A hA S v hP)
    | some p =>
      let seg := actual_hull_reduced_segment (hA:=hA) v p hx hP
      by_cases hs : seg.ordinalList.length≤short
      · have hp : p∈actualKeptOrdinalHull A hA S short := entire_short_path_retained seg short hs p
          (List.mem_cons_of_mem _ (until_special_head_member _ _ seg.path))
        have hp' := (actual_ordinal_hull_parent_agrees A hA S v p).mp hP
        exact .short ⟨p,hp⟩ (hA.2 _ _ hp') hp'
      · have ht : short+1≤seg.ordinalList.length := by omega
        exact .mixed short (ordinal_mixed_suffix_of_tip_first A hA short seg.ordinalList ht
          (actual_hull_segment_is_parent_chain seg)) (actual_mixed_suffix_tip_exact seg short ht)
  · let q := actual_retained_non_special_has_short_parent short v x.property hx
    let p := Classical.choose q
    have hp := Classical.choose_spec q
    have hP := (actual_ordinal_hull_parent_agrees A hA S v p).mp hp.2
    exact .short ⟨p,hp.1⟩ (hA.2 _ _ hP) hP

#print axioms actual_kept_source
#print axioms actual_mixed_suffix_tip_exact
end
end JSP960.CriticalQuery.FixedSample

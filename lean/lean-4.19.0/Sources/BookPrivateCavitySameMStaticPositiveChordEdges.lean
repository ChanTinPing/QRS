module


public import BookPrivateCavitySameMStaticPositivePathEdges
public import BookPrivateCavitySameMStaticPositiveChordRank
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

abbrev PositiveChordEdgeSlot (L : ℕ) (both : Bool) :=
  (Fin L⊕Fin (L+1))⊕Fin (if both then 2 else 1)

def chordSlotEndpoint {L : ℕ} {both : Bool} (i : Fin (if both then 2 else 1)) : PositivePathVertex L :=
  if i.val=0 then .inr 0 else .inr (Fin.last L)

def rawPositiveChordEdge {L : ℕ} {both : Bool} :
    PositiveChordEdgeSlot L both→PositiveChordVertex L×PositiveChordVertex L
  | .inl p => (.inl (rawPositivePathEdge p).1,.inl (rawPositivePathEdge p).2)
  | .inr i => (.inl (chordSlotEndpoint i),.inr ())

theorem chordSlotEndpoint_adj {L : ℕ} {both : Bool} (i : Fin (if both then 2 else 1)) :
    positiveChordEndpoint (L:=L) both (chordSlotEndpoint i) := by
  unfold chordSlotEndpoint positiveChordEndpoint
  split
  · exact Or.inl rfl
  · rename_i h
    have hb : both=true := by
      cases both
      · have hi : i.val<1 := i.isLt
        omega
      · rfl
    exact Or.inr ⟨hb,rfl⟩

theorem chordSlotEndpoint_injective {L : ℕ} (hL : 0<L) {both : Bool} :
    Function.Injective (@chordSlotEndpoint L both) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hn : (0 : Fin (L+1))≠Fin.last L := by
    intro h
    have h' := congrArg Fin.val h
    change 0=L at h'
    omega
  unfold chordSlotEndpoint at h
  split at h <;> split at h
  · exact Fin.ext (by omega)
  · exact False.elim (hn (Sum.inr.inj h))
  · exact False.elim (hn (Sum.inr.inj h.symm))
  · apply Fin.ext
    split at hx <;> split at hy <;> omega

theorem rawPositiveChordEdge_injective {L : ℕ} (hL : 0<L) {both : Bool} :
    Function.Injective (@rawPositiveChordEdge L both) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (rawPositivePathEdge_injective (Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
      (Sum.inl.inj (congrArg Prod.snd h))))
  · exact False.elim (Sum.noConfusion (congrArg Prod.snd h))
  · exact False.elim (Sum.noConfusion (congrArg Prod.snd h))
  · exact congrArg Sum.inr (chordSlotEndpoint_injective hL (Sum.inl.inj (congrArg Prod.fst h)))

theorem rawPositiveChordEdge_no_reverse {L : ℕ} {both : Bool} (x y : PositiveChordEdgeSlot L both) :
    rawPositiveChordEdge x≠((rawPositiveChordEdge y).2,(rawPositiveChordEdge y).1) := by
  intro h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact rawPositivePathEdge_no_reverse x y (Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
      (Sum.inl.inj (congrArg Prod.snd h)))
    | inr y => exact Sum.noConfusion (congrArg Prod.fst h)
  | inr x =>
    cases y with
    | inl y => exact Sum.noConfusion (congrArg Prod.snd h)
    | inr y => exact Sum.noConfusion (congrArg Prod.fst h)

theorem rawPositiveChordEdge_adj {L : ℕ} {both : Bool} (i : PositiveChordEdgeSlot L both) :
    positiveChordTemplateAdj both (rawPositiveChordEdge i).1 (rawPositiveChordEdge i).2 := by
  cases i with
  | inl i => exact rawPositivePathEdge_adj i
  | inr i => exact chordSlotEndpoint_adj i

noncomputable def orientedPositiveChordEdges {L : ℕ} (a : PositiveChordVertex L) :
    Finset (PositiveChordVertex L×PositiveChordVertex L) := by
  classical
  exact Finset.univ.image (fun i : PositiveChordEdgeSlot L (chordRankKeepLast a) =>
    orientPositiveEdge (positiveChordRank a) (rawPositiveChordEdge i))

theorem orientedPositiveChordEdges_card {L : ℕ} (hL : 0<L) (a : PositiveChordVertex L) :
    (orientedPositiveChordEdges a).card=2*L+1+(if chordRankKeepLast a then 2 else 1) := by
  classical
  unfold orientedPositiveChordEdges
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_sum]
    omega
  · intro x y h
    rcases orientPositiveEdge_eq_cases _ h with h|h
    · exact rawPositiveChordEdge_injective hL h
    · exact False.elim (rawPositiveChordEdge_no_reverse x y h)

theorem positiveChordAdj_sym {L : ℕ} (both : Bool) (x y : PositiveChordVertex L) :
    positiveChordTemplateAdj both x y→positiveChordTemplateAdj both y x := by
  cases x <;> cases y
  · exact positivePathAdj_sym _ _
  · exact id
  · exact id
  · exact id

theorem orientedPositiveChordEdges_member {L : ℕ} (a : PositiveChordVertex L) (e : PositiveChordVertex L×PositiveChordVertex L)
    (he : e∈orientedPositiveChordEdges a) :
    positiveChordTemplateAdj (chordRankKeepLast a) e.1 e.2 ∧ positiveChordRank a e.1<positiveChordRank a e.2 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  have hn : (rawPositiveChordEdge i).1≠(rawPositiveChordEdge i).2 := by
    intro h
    exact rawPositiveChordEdge_no_reverse i i (Prod.ext h h.symm)
  exact ⟨orientPositiveEdge_adj _ _ (positiveChordAdj_sym _) (rawPositiveChordEdge_adj i) _ hi.symm,
    orientPositiveEdge_order _ (positiveChordRank_injective a) hn _ hi.symm⟩

theorem orientedPositiveChordEdges_indeg {L : ℕ} (a v : PositiveChordVertex L) :
    ((orientedPositiveChordEdges a).filter (fun e=>e.2=v)).card≤2 := by
  classical
  refine (Finset.card_le_card_of_injOn (t:=chordEarlierRoster a v) Prod.fst ?_ ?_).trans
    (positiveChordRank_earlier_card a v)
  · intro e he
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp he
    have he' := orientedPositiveChordEdges_member a e hm
    exact (chordEarlierRoster_mem _ _ _).mpr (hh ▸ he')
  · intro x hx y hy h
    exact Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

end JSP960.BookPrivateCavity.SameM


module

public import BookSingleSurvivalPathProjection
public import BookSingleSurvivalPriorCompetition
@[expose] public section

/-!
# Retained path words certify off-pattern disjointness

These properties are purely on logical names and hold even when two
incomparable cones reuse a physical triangle. A prospective competitor
is a non-selected child of a selected call. Distinct such competitors
cannot contain one another, and cannot contain a selected clock.
-/
namespace JSP960.BookSingleSurvival.SelectedChildren

open TerminalInvariants RemovalProcess Catalog Eager Visits PriorCompetition CompetitionCones
open scoped List
universe u v
noncomputable section

theorem prefix_of_snoc_ne {T : Type*} {short parent : List T} {last : T}
    (h : short <+: parent ++ [last]) (hne : short ≠ parent ++ [last]) :
    short <+: parent := by
  have hh := h.length_le
  have hLen : short.length ≤ parent.length := by
    by_contra! hz
    have heq : short.length = (parent ++ [last]).length := by simp at hh ⊢; omega
    exact hne (h.eq_of_length heq)
  have hS := List.prefix_iff_eq_take.mp h
  rw [List.take_append_of_le_length hLen] at hS
  exact List.prefix_iff_eq_take.mpr hS

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
variable {V : Type v} [LinearOrder V]

def PrefixClosed (keep : Root → List (OfferType os) → Prop) : Prop :=
  ∀ r a b, keep r b → a <+: b → a ≠ [] → keep r a

/-- Either of the two retained birth paths, including any nonempty prefix.
The two paths may start at one or two roots and may share a stem. -/
def selected (r s : Root) (a b : List (OfferType os)) (k : Root)
    (w : List (OfferType os)) : Prop :=
  w ≠ [] ∧ ((k = r ∧ w <+: a) ∨ (k = s ∧ w <+: b))

theorem selected_prefix_closed (r s : Root) (a b : List (OfferType os)) :
    PrefixClosed (selected r s a b) := by
  intro z u w hw hp hne
  rcases hw.2 with hh | hh
  · exact ⟨hne,Or.inl ⟨hh.1,hp.trans hh.2⟩⟩
  · exact ⟨hne,Or.inr ⟨hh.1,hp.trans hh.2⟩⟩

def Encoded (focus : Root → Finset (HostEdge g)) (o : Address Root g os L) : Prop :=
  ∃ p : List (OfferType os), p.length ≤ L ∧
      o.1 = follow (rootCall o.1.root (focus o.1.root)) p

theorem encoded_word_injective (focus : Root → Finset (HostEdge g)) {o p : Address Root g os L}
    (ho : Encoded focus o) (hp : Encoded focus p)
    (hr : o.1.root = p.1.root) (hWord : word o = word p) : o = p := by
  obtain ⟨a,ha,hA⟩ := ho
  obtain ⟨b,hb,hB⟩ := hp
  have hoEq : word o = a ++ [o.2] := by
    have hh : o = (follow (rootCall (L:=L) o.1.root (focus o.1.root)) a,o.2) := Prod.ext hA rfl
    conv_lhs => rw [hh]
    exact word_on_path _ _ _ ha _
  have hpEq : word p = b ++ [p.2] := by
    have hh : p = (follow (rootCall (L:=L) p.1.root (focus p.1.root)) b,p.2) := Prod.ext hB rfl
    conv_lhs => rw [hh]
    exact word_on_path _ _ _ hb _
  have hEq : a.concat o.2 = b.concat p.2 := by
    simpa only [List.concat_eq_append] using hoEq.symm.trans (hWord.trans hpEq)
  obtain ⟨hPath,hT⟩ := List.concat_inj.mp hEq
  apply Prod.ext _ hT
  calc
    o.1 = follow (rootCall o.1.root (focus o.1.root)) a := hA
    _ = follow (rootCall p.1.root (focus p.1.root)) b := by rw [hr,hPath]
    _ = p.1 := hB.symm

/-- An off-pattern branch may start directly at a root, but in the
lower-bound application those root tests can be dropped entirely. -/
def OffPath (keep : Root → List (OfferType os) → Prop) (o : Address Root g os L) : Prop :=
  ¬keep o.1.root (word o) ∧
  ∃ parent x, word o = parent ++ [x] ∧ (parent = [] ∨ keep o.1.root parent)

theorem off_disjoint_from_selected (keep : Root → List (OfferType os) → Prop)
    (hC : PrefixClosed keep) {off q : Address Root g os L}
    (hOff : OffPath keep off) (hQ : keep q.1.root (word q)) : q ∉ Cone off := by
  intro hh
  have h := hC q.1.root (word off) (word q) hQ hh.2 (by simp [word])
  exact hOff.1 (hh.1 ▸ h)

theorem distinct_off_cones (keep : Root → List (OfferType os) → Prop)
    (hC : PrefixClosed keep) (focus : Root → Finset (HostEdge g))
    {a b : Address Root g os L} (ha : OffPath keep a) (hb : OffPath keep b)
    (hA : Encoded focus a) (hB : Encoded focus b)
    (hne : a ≠ b) : Disjoint (Cone a) (Cone b) := by
  by_cases hr : a.1.root = b.1.root
  · have hW : word a ≠ word b := fun h => hne (encoded_word_injective focus hA hB hr h)
    have hOff {a b : Address Root g os L}
        (ha : OffPath keep a) (hb : OffPath keep b)
        (hr : a.1.root = b.1.root) (hne : word a ≠ word b) :
        ¬word a <+: word b := by
      intro h
      obtain ⟨p,x,hp,hCall⟩ := hb.2
      rw [hp] at h hne
      have hx := prefix_of_snoc_ne h hne
      have hN : word a ≠ [] := by simp [word]
      rcases hCall with rfl | hc
      · exact hN ((List.prefix_iff_eq_take.mp hx).trans (by simp))
      · exact ha.1 (hr.symm ▸ hC _ _ _ hc hx hN)
    exact cone_disjoint_of_incomparable a b (hOff ha hb hr hW) (hOff hb ha hr.symm hW.symm)
  · exact cone_disjoint_of_root_ne a b hr

/-- Take a specified cut between two adjacent vertices of the selected
chain. The logical parent and the remaining child fuel are the ones
used by the actual scanner, not a new clock experiment. -/
theorem chain_split_competitor (get : Address Root g os L → V)
    (fuel : Nat) (c : Call Root g os L) (t : V) (pre tail : List (OfferType os))
    (T : OfferType os)
    (h : pathConditions get fuel c t (pre ++ T::tail)) :
    pre.length < fuel ∧
    let s := follow c pre
    (s,T) ∈ catalog s ∧
    ∀ o ∈ catalog s, get o < get (s,T) →
      (canonicalVisits (nextCall o) (fuel - pre.length - 1) (get o) get).2 = false := by
  induction pre generalizing fuel c t with
  | nil =>
    cases fuel with
    | zero => exact h.elim
    | succ j =>
      simp only [List.nil_append,pathConditions] at h
      exact ⟨Nat.zero_lt_succ j,h.1.1,h.1.2.2⟩
  | cons p pre ih =>
    cases fuel with
    | zero => exact h.elim
    | succ j =>
      have hSub : pathConditions get j (nextCall (c,p)) (get (c,p)) (pre ++ T::tail) := h.2
      rcases ih j (nextCall (c,p)) (get (c,p)) hSub with ⟨hLen,hCat,hAll⟩
      refine ⟨by simpa using hLen,hCat,?_⟩
      intro o ho hTime
      have hEq : j + 1 - (p::pre).length - 1 = j - pre.length - 1 := by simp
      rw [hEq]
      exact hAll o ho hTime

/-- The selected-path test is available at its finite remaining fuel,
and can be rewritten as the exact private half-branch failure event used
in the product formula. -/
theorem chain_competitor_failed (get : Address Root g os L → ℝ)
    (fuel : Nat) (c : Call Root g os L) (t : ℝ) (pre tail : List (OfferType os))
    (T : OfferType os) (h : pathConditions get fuel c t (pre ++ T::tail))
    (o : Address Root g os L) (ho : o ∈ catalog (follow c pre))
    (ht : get o < get (follow c pre,T)) :
    CompetitionConditioning.rawFailed o (fuel - pre.length - 1) get := by
  have hp := (chain_split_competitor get fuel c t pre tail T h).2.2 o ho ht
  have he := congrArg Prod.snd (canonicalVisits_replays (nextCall o)
    (fuel - pre.length - 1) (get o) get)
  exact he.symm.trans hp

theorem head_of_nonempty_prefix {T : Type*} {a b : List T} (hp : a <+: b) (ha : a ≠ []) :
    a.head? = b.head? := by
  obtain ⟨s,rfl⟩ := hp
  cases a with
  | nil => exact (ha rfl).elim
  | cons x xs => rfl

theorem firstBlock_eq_word_head (o : Address Root g os L) :
    firstBlock o = (o.1.root, (word o).head?) := by
  unfold firstBlock word
  rw [List.getLast?_eq_head?_reverse,List.reverse_cons]

/-- A competitor whose parent is not a root sits under the same single
first-level clock as that parent. Ignoring root competitors is what
makes the conditional all-positive loss pay at most two first blocks. -/
def NonrootOff (keep : Root → List (OfferType os) → Prop) (o : Address Root g os L) : Prop :=
  ¬keep o.1.root (word o) ∧
    ∃ par x, word o = par ++ [x] ∧ par ≠ [] ∧ keep o.1.root par

theorem NonrootOff.off {keep : Root → List (OfferType os) → Prop}
    {o : Address Root g os L} (h : NonrootOff keep o) : OffPath keep o := by
  obtain ⟨par,x,hs,_,hk⟩ := h.2
  exact ⟨h.1,par,x,hs,Or.inr hk⟩

theorem selected_firstBlock (r s : Root) (a b : List (OfferType os)) (q : Address Root g os L)
    (hq : selected r s a b q.1.root (word q)) :
    firstBlock q = (r,a.head?) ∨ firstBlock q = (s,b.head?) := by
  rw [firstBlock_eq_word_head]
  rcases hq.2 with h | h
  · exact Or.inl (Prod.ext h.1 (head_of_nonempty_prefix h.2 hq.1))
  · exact Or.inr (Prod.ext h.1 (head_of_nonempty_prefix h.2 hq.1))

theorem nonroot_cone_firstBlock (r s : Root) (a b : List (OfferType os))
    (o q : Address Root g os L)
    (hOff : NonrootOff (selected r s a b) o) (hq : q ∈ Cone o) :
    firstBlock q = (r,a.head?) ∨ firstBlock q = (s,b.head?) := by
  obtain ⟨p,i,hW,hp,hSel⟩ := hOff.2
  have hpref : p <+: word q := (hW ▸ List.prefix_append p [i]).trans hq.2
  rw [firstBlock_eq_word_head,← head_of_nonempty_prefix hpref hp]
  rcases hSel.2 with h | h
  · exact Or.inl (Prod.ext (hq.1.trans h.1) (head_of_nonempty_prefix h.2 hp))
  · exact Or.inr (Prod.ext (hq.1.trans h.1) (head_of_nonempty_prefix h.2 hp))

/-- Every queried coordinate of this prospective witness lies in the
at-most-two first-level blocks of its selected ancestry. No positivity
condition at any other book root or competitor needs to be paid. -/
theorem width_two_witness_support (r s : Root) (a b : List (OfferType os)) (q : Address Root g os L)
    (hq : selected r s a b q.1.root (word q) ∨
      ∃ o, NonrootOff (selected r s a b) o ∧ q ∈ Cone o) :
    firstBlock q = (r,a.head?) ∨ firstBlock q = (s,b.head?) := by
  rcases hq with hSel | ⟨o,hOff,ho⟩
  · exact selected_firstBlock r s a b q hSel
  · exact nonroot_cone_firstBlock r s a b o q hOff ho

end
end JSP960.BookSingleSurvival.SelectedChildren

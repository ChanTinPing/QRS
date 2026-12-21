module

public import RemovalTerminalLawEarlyTrackingBFLCovariance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants
open scoped BigOperators

def ladderIncoming (s : LadderState) (y : ℕ) : Finset Edge :=
  s.edges.filter (fun e => e.2=y)

def LadderIncomingTwo (s : LadderState) : Prop :=
  ∀ y, (ladderIncoming s y).card ≤ 2

theorem ladderAppend_incoming_old (s : LadderState) (o : Option ℕ) (y : ℕ)
    (hy : y≠s.last+1) :
    ladderIncoming (ladderAppend s o) y=ladderIncoming s y := by
  ext e
  cases o with
  | none =>
    simp only [ladderIncoming,ladderAppend,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨h|h,he⟩
      · subst e
        exact (hy he.symm).elim
      · exact ⟨h,he⟩
    · rintro ⟨h,he⟩
      exact ⟨Or.inr h,he⟩
  | some x =>
    simp only [ladderIncoming,ladderAppend,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨(h|h|h),he⟩
      · subst e
        exact (hy he.symm).elim
      · subst e
        exact (hy he.symm).elim
      · exact ⟨h,he⟩
    · rintro ⟨h,he⟩
      exact ⟨Or.inr (Or.inr h),he⟩

theorem ladderAppend_incoming_two (s : LadderState) (o : Option ℕ)
    (hs : LadderGood s) (h : LadderIncomingTwo s) : LadderIncomingTwo (ladderAppend s o) := by
  intro y
  by_cases hy : y=s.last+1
  · subst y
    have hz : ladderIncoming s (s.last+1)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
      have hb := (hs.2.1 _ he).2
      omega
    cases o with
    | none =>
      have hsub : ladderIncoming (ladderAppend s none) (s.last+1) ⊆ {(s.last,s.last+1)} := by
        intro e he
        obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
        change e∈insert (s.last,s.last+1) s.edges at he
        rcases Finset.mem_insert.mp he with rfl|he
        · simp
        · have hc : e∈ladderIncoming s (s.last+1) := Finset.mem_filter.mpr ⟨he,he'⟩
          simp [hz] at hc
      exact (Finset.card_le_card hsub).trans (by simp)
    | some x =>
      have hsub : ladderIncoming (ladderAppend s (some x)) (s.last+1) ⊆
          {(x,s.last+1),(s.last,s.last+1)} := by
        intro e he
        obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
        change e∈insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) at he
        rcases Finset.mem_insert.mp he with rfl|he
        · simp
        rcases Finset.mem_insert.mp he with rfl|he
        · simp
        · have hc : e∈ladderIncoming s (s.last+1) := Finset.mem_filter.mpr ⟨he,he'⟩
          simp [hz] at hc
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · rw [ladderAppend_incoming_old s o y hy]
    exact h y

theorem ladderStep_incoming_two (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (hi : LadderIncomingTwo s) (h : ladderStep s c=some t) :
    LadderIncomingTwo t := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_incoming_two s none hs hi
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_incoming_two s (some (s.last-1)) hs hi
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases hs' : s.other with
      | none => simp [hs'] at h
      | some x =>
        rw [hs'] at h
        change some (ladderAppend s (some x))=some t at h
        simp only [Option.some.injEq] at h
        subst t
        exact ladderAppend_incoming_two s (some x) hs hi
    · simp at h

theorem ladderRun_incoming_two (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hi : LadderIncomingTwo s) (h : ladderRun s w=some t) :
    LadderIncomingTwo t := by
  induction w generalizing s with
  | nil => simp [ladderRun] at h; subst t; exact hi
  | cons c w ih =>
    cases hu : ladderStep s c with
    | none => simp [ladderRun,hu] at h
    | some u =>
      exact ih u (ladderStep_good_count s u c hs hu).1
        (ladderStep_incoming_two s u c hs hi hu) (by simpa [ladderRun,hu] using h)

/-- Any rooted extension whose new tested edges have their larger
endpoint among its new vertices has rooted density at most two.
In particular this applies to every forward subextension with the
entire chronological prefix fixed. It is not the four-root backward
balance lemma. -/
theorem ladder_new_edge_density_le_two (s : LadderState) (hi : LadderIncomingTwo s)
    (U : Finset ℕ) (E : Finset Edge)
    (h : ∀ e∈E,e∈s.edges ∧ e.2∈U) :
    E.card≤2*U.card := by
  classical
  have hk : E.card = ∑ y ∈ U,(E.filter (fun e => e.2=y)).card :=
    Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) fun e he => (h e he).2
  rw [hk]
  calc
    _ ≤ ∑ y ∈ U, (ladderIncoming s y).card := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.card_le_card
      intro e he
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(h e he).1,he'⟩
    _ ≤ ∑ _y ∈ U, (2:ℕ) := Finset.sum_le_sum fun y _ => hi y
    _ = _ := by simp [mul_comm]


theorem ladderAppend_only_new_larger_endpoint (s : LadderState) (o : Option ℕ)
    (e : Edge) (he : e∈(ladderAppend s o).edges) (hle : e.2≤s.last) :
    e∈s.edges := by
  cases o with
  | none =>
    change e∈insert (s.last,s.last+1) s.edges at he
    rcases Finset.mem_insert.mp he with h|h
    · rw [h] at hle
      simp at hle
    · exact h
  | some x =>
    change e∈insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) at he
    rcases Finset.mem_insert.mp he with h|h
    · rw [h] at hle
      simp at hle
    rcases Finset.mem_insert.mp h with h|h
    · rw [h] at hle
      simp at hle
    · exact h

theorem ladderStep_only_new_larger_endpoint (s t : LadderState) (c : LadderLetter)
    (h : ladderStep s c=some t) (e : Edge) (he : e∈t.edges) (hle : e.2≤s.last) :
    e∈s.edges := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_only_new_larger_endpoint s none e he hle
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_only_new_larger_endpoint s (some (s.last-1)) e he hle
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases hs' : s.other with
      | none => simp [hs'] at h
      | some x =>
        rw [hs'] at h
        change some (ladderAppend s (some x))=some t at h
        simp only [Option.some.injEq] at h
        subst t
        exact ladderAppend_only_new_larger_endpoint s (some x) e he hle
    · simp at h

theorem ladderRun_only_new_larger_endpoint (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w=some t)
    (e : Edge) (he : e∈t.edges) (hle : e.2≤s.last) : e∈s.edges := by
  induction w generalizing s with
  | nil =>
    simp [ladderRun] at h
    subst t
    exact he
  | cons c w ih =>
    cases hu : ladderStep s c with
    | none => simp [ladderRun,hu] at h
    | some u =>
      have hs' := ladderStep_good_count s u c hs hu
      have hle' : e.2≤u.last := by have := hs'.2.1; omega
      exact ladderStep_only_new_larger_endpoint s u c hu e
        (ih u hs'.1 (by simpa [ladderRun,hu] using h) hle') hle

/-- A no-escape chronological forward extension has exactly two new
edges per new vertex, and every rooted subextension has at most two
new edges per new vertex. This is the full-prefix balanced case. -/
theorem ladderRun_forward_noescape_balanced (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hi : LadderIncomingTwo s)
    (h : ladderRun s w=some t) (hno : .escape∉w) :
    let U := Finset.Ioc s.last t.last;
    let E := t.edges \ s.edges;
    E.card=2*U.card ∧
    ∀ U₀⊆U, ∀ E₀⊆E, (∀ e∈E₀,e.2∈U₀) → E₀.card≤2*U₀.card := by
  let U := Finset.Ioc s.last t.last
  let E := t.edges \ s.edges
  have hrun := ladderRun_good_count s t w hs h
  have hmono := ladderRun_edges_mono s t w h
  have hi' := ladderRun_incoming_two s t w hs hi h
  have hw : (w.map LadderLetter.edgeCount).sum=2*w.length := by
    have hh := ladder_weight_sum w
    have hfl : w.filter (·=.escape)=[] := by
      rw [List.filter_eq_nil_iff]
      simp only [decide_eq_true_eq]
      intro c hc
      exact fun h => hno (h ▸ hc)
    rw [hfl] at hh
    simpa using hh
  have hU : U.card=w.length := by
    change (Finset.Ioc s.last t.last).card=_
    rw [Nat.card_Ioc,hrun.2.1]
    omega
  refine ⟨?_,?_⟩
  · change (t.edges \ s.edges).card=2*U.card
    rw [Finset.card_sdiff_of_subset hmono,hU,hrun.2.2,hw]
    omega
  · intro U₀ _ E₀ hE₀ hU₀
    exact ladder_new_edge_density_le_two t hi' U₀ E₀ (fun e he =>
      ⟨(Finset.mem_sdiff.mp (hE₀ he)).1,hU₀ e he⟩)

end JSP960.RemovalTerminalLaw

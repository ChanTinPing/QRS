module

public import RemovalTerminalLawEarlyTrackingExtensionRoles
@[expose] public section

/-! Deterministic triangle-ladder constructors for BFL §4, separated
from the probabilistic closure and backward/forward density lemmas. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

inductive LadderLetter
  | escape
  | zero
  | one
  deriving DecidableEq

structure LadderState where
  last : ℕ
  other : Option ℕ
  edges : Finset Edge
  deriving DecidableEq

def emptyLadder : LadderState := ⟨1,none,∅⟩

def ladderAppend (s : LadderState) (v : Option ℕ) : LadderState :=
  ⟨s.last+1,v,
    match v with
    | none => insert (s.last,s.last+1) s.edges
    | some x => insert (x,s.last+1) (insert (s.last,s.last+1) s.edges)⟩

/-- A zero goes back to the preceding vertex's other predecessor.
A one uses the penultimate vertex; a single escape adds only one edge. -/
def ladderStep (s : LadderState) : LadderLetter→Option LadderState
  | .escape => some (ladderAppend s none)
  | .one => some (ladderAppend s (some (s.last-1)))
  | .zero =>
      if 3≤s.last then s.other.map (fun x => ladderAppend s (some x)) else none

def ladderRun (s : LadderState) (w : List LadderLetter) : Option LadderState :=
  match w with
  | [] => some s
  | c::w => (ladderStep s c).bind (fun t => ladderRun t w)

def LadderGood (s : LadderState) : Prop :=
  1≤s.last ∧ (∀ e∈s.edges,e.1<e.2 ∧ e.2≤s.last) ∧
    ∀ x∈s.other,x<s.last

def LadderLetter.edgeCount : LadderLetter→ℕ
  | .escape => 1
  | .zero => 2
  | .one => 2

theorem ladderAppend_good_count (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x∈v,x<s.last) :
    LadderGood (ladderAppend s v) ∧ (ladderAppend s v).last=s.last+1 ∧
      (ladderAppend s v).edges.card=s.edges.card+(if v.isSome then 2 else 1) := by
  obtain ⟨hl,he,ho⟩ := hs
  have hnew : (s.last,s.last+1)∉s.edges := by
    intro h
    have hle := (he _ h).2
    dsimp at hle
    omega
  cases v with
  | none =>
    refine ⟨⟨by simp [ladderAppend],?_,by simp [ladderAppend]⟩,rfl,?_⟩
    · intro e h
      change e∈insert (s.last,s.last+1) s.edges at h
      rcases Finset.mem_insert.mp h with rfl|h
      · change s.last<s.last+1 ∧ s.last+1≤s.last+1
        omega
      · exact ⟨(he _ h).1,(he _ h).2.trans (Nat.le_succ _)⟩
    · simp [ladderAppend,Finset.card_insert_of_notMem hnew]
  | some x =>
    have hx : x<s.last := hv x (by simp)
    have hno : (x,s.last+1)∉insert (s.last,s.last+1) s.edges := by
      intro h
      rcases Finset.mem_insert.mp h with h|h
      · have hh := congrArg Prod.fst h
        dsimp at hh
        omega
      · have hle := (he _ h).2
        dsimp at hle
        omega
    refine ⟨⟨by simp [ladderAppend],?_,?_⟩,rfl,?_⟩
    · intro e h
      change e∈insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) at h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨hx.trans (Nat.lt_succ_self _),le_rfl⟩
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨Nat.lt_succ_self _,le_rfl⟩
      · exact ⟨(he _ h).1,(he _ h).2.trans (Nat.le_succ _)⟩
    · intro y h
      change y∈(some x : Option ℕ) at h
      have hh : y=x := (by simpa using h : x=y).symm
      rw [hh]
      exact hx.trans (Nat.lt_succ_self _)
    · rw [show (ladderAppend s (some x)).edges =
        insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) by rfl,
        Finset.card_insert_of_notMem hno,Finset.card_insert_of_notMem hnew]
      rfl

theorem ladderStep_good_count (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c=some t) :
    LadderGood t ∧ t.last=s.last+1 ∧ t.edges.card=s.edges.card+c.edgeCount := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_good_count s none hs (by simp)
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    apply ladderAppend_good_count s (some (s.last-1)) hs
    intro x hx
    have hx' : x=s.last-1 := (by simpa using hx : s.last-1=x).symm
    rw [hx']
    have hl := hs.1
    omega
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
        apply ladderAppend_good_count s (some x) hs
        intro y hy
        have hy' : y∈s.other := by rw [hs']; exact hy
        exact hs.2.2 y hy'
    · simp at h

theorem ladderRun_good_count (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w=some t) :
    LadderGood t ∧ t.last=s.last+w.length ∧
      t.edges.card=s.edges.card+(w.map LadderLetter.edgeCount).sum := by
  induction w generalizing s with
  | nil =>
    simp [ladderRun] at h
    subst t
    exact ⟨hs,by simp,by simp⟩
  | cons c w ih =>
    cases he : ladderStep s c with
    | none => simp [ladderRun,he] at h
    | some u =>
      have hu := ladderStep_good_count s u c hs he
      have ht := ih u hu.1 (by simpa [ladderRun,he] using h)
      exact ⟨ht.1,by simp only [List.length_cons]; omega,
        by simp only [List.map_cons,List.sum_cons]; omega⟩

theorem ladder_weight_sum (w : List LadderLetter) :
    (w.map LadderLetter.edgeCount).sum+(w.filter (·=.escape)).length=2*w.length := by
  induction w with
  | nil => simp
  | cons c w ih => cases c <;> simp [LadderLetter.edgeCount] <;> omega

/-- The exact scaling is n^k p^(2k−s), where s counts escapes. -/
theorem ladder_count_exponents (t : LadderState) (w : List LadderLetter)
    (h : ladderRun emptyLadder w=some t) :
    t.last=1+w.length ∧ t.edges.card+(w.filter (·=.escape)).length=2*w.length := by
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have H := ladderRun_good_count emptyLadder t w h0 h
  exact ⟨H.2.1,by simpa [H.2.2,emptyLadder] using ladder_weight_sum w⟩


/-- Appended last-vertex neighbors are exactly the chain predecessor
and the optional older predecessor kept in the constructor state. -/
theorem ladderAppend_incoming_exact (s : LadderState) (v : Option ℕ) (hs : LadderGood s) :
    ∀ x, (x,s.last+1)∈(ladderAppend s v).edges ↔ x=s.last ∨ x∈v := by
  intro x
  have hno : (x,s.last+1)∉s.edges := by
    intro h
    have he := (hs.2.1 _ h).2
    change s.last+1≤s.last at he
    omega
  cases v with
  | none => simp [ladderAppend,hno]
  | some y =>
    simp only [ladderAppend,Finset.mem_insert,Prod.mk.injEq,and_true,hno,or_false,Option.mem_def,
      Option.some.injEq]
    tauto

theorem ladderRun_append (s : LadderState) (u v : List LadderLetter) :
    ladderRun s (u++v)=(ladderRun s u).bind (fun t => ladderRun t v) := by
  induction u generalizing s with
  | nil => simp [ladderRun]
  | cons c u ih =>
    cases h : ladderStep s c <;> simp [ladderRun,h,ih]

/-- From a valid escape at a cut label, all future tested edges stay
on one side or attach directly at the label. -/
def LadderCutAfter (a : ℕ) (s : LadderState) : Prop :=
  a+1≤s.last ∧ (∀ x∈s.other,a≤x) ∧ ∀ ed∈s.edges, ¬(ed.1<a ∧ a<ed.2)

theorem ladderAppend_cutAfter (a : ℕ) (s : LadderState) (o : Option ℕ)
    (hs : LadderCutAfter a s) (ho : ∀ x∈o,a≤x) :
    LadderCutAfter a (ladderAppend s o) := by
  obtain ⟨ha,hother,he⟩ := hs
  refine ⟨?_,ho,?_⟩
  · change a+1≤s.last+1
    omega
  cases o with
  | none =>
    intro ed hh
    change ed∈insert (s.last,s.last+1) s.edges at hh
    rcases Finset.mem_insert.mp hh with rfl|hh
    · intro h
      have h' := h.1
      change s.last<a at h'
      omega
    · exact he _ hh
  | some x =>
    intro ed hh
    change ed∈insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) at hh
    rcases Finset.mem_insert.mp hh with rfl|hh
    · intro h
      have h' := h.1
      change x<a at h'
      have hx := ho x (by simp)
      omega
    rcases Finset.mem_insert.mp hh with rfl|hh
    · intro h
      have h' := h.1
      change s.last<a at h'
      omega
    · exact he _ hh

theorem ladderStep_cutAfter (a : ℕ) (s t : LadderState)
    (c : LadderLetter) (hs : LadderCutAfter a s) (h : ladderStep s c=some t) :
    LadderCutAfter a t := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact ladderAppend_cutAfter a s none hs (by simp)
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    apply ladderAppend_cutAfter a s (some (s.last-1)) hs
    intro x hx
    have hx' : x=s.last-1 := (by simpa using hx : s.last-1=x).symm
    rw [hx']
    have hl := hs.1
    omega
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
        apply ladderAppend_cutAfter a s (some x) hs
        intro y hy
        have hy' : y∈s.other := by rw [hs']; exact hy
        exact hs.2.1 y hy'
    · simp at h

theorem ladderRun_cutAfter (a : ℕ) (s t : LadderState) (w : List LadderLetter)
    (hs : LadderCutAfter a s) (h : ladderRun s w=some t) : LadderCutAfter a t := by
  induction w generalizing s with
  | nil =>
    simp [ladderRun] at h
    subst t
    exact hs
  | cons c w ih =>
    cases he : ladderStep s c with
    | none => simp [ladderRun,he] at h
    | some u =>
      have hu := ladderStep_cutAfter a s u c hs he
      exact ih u hu (by simpa [ladderRun,he] using h)

/-- BFL's escape label really separates the future ladder at that
vertex, not just its abstract sequence of attachment symbols. -/
theorem ladder_cut_from_escape (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s (.escape::w)=some t) :
    ∀ ed∈t.edges, ¬(ed.1<s.last ∧ s.last<ed.2) := by
  let u := ladderAppend s none
  have hu : LadderCutAfter s.last u := by
    refine ⟨le_rfl,by simp [u,ladderAppend],?_⟩
    intro ed hh
    change ed∈insert (s.last,s.last+1) s.edges at hh
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact fun hp => (Nat.lt_irrefl _ hp.1).elim
    · exact fun hp => (Nat.not_lt_of_ge (hs.2.1 _ hh).2) hp.2
  have hb : ladderRun u w=some t := by simpa [ladderRun,ladderStep,u] using h
  exact (ladderRun_cutAfter s.last u t w hu hb).2.2

end JSP960.RemovalTerminalLaw

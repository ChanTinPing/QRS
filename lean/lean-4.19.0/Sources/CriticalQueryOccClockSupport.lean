module

public import CriticalQueryTripleOccTrie
@[expose] public section

/-!
# Positive-support payment for marked private branching paths
Only one Bernoulli clock is paid for each newly entered occurrence.
Splitting a path at a marked ancestor partitions its coordinate support.
Two branches are disjoint exactly after their genuinely different first
child. These are the product factors used in the three-mark ancestor sum.
-/
namespace JSP960.CriticalQuery.Reference.Occurrence
open Finset TripleGenealogy
variable {V : Type*} [DecidableEq V]

def forwardCoords (s : List V) : List V→Finset (List V)
  | [] => ∅
  | x::xs => insert (s++[x]) (forwardCoords (s++[x]) xs)

theorem mem_forwardCoords (s p w : List V) :
    w∈forwardCoords s p ↔ ∃ a b, a≠[] ∧ p=a++b ∧ w=s++a := by
  induction p generalizing s with
  | nil =>
    constructor
    · simp [forwardCoords]
    · rintro ⟨a,b,ha,hp,_⟩
      exact (ha (List.append_eq_nil_iff.mp hp.symm).1).elim
  | cons x xs ih =>
    rw [forwardCoords,mem_insert,ih]
    constructor
    · rintro (rfl | ⟨a,b,ha,hp,hw⟩)
      · exact ⟨[x],xs,by simp,rfl,rfl⟩
      · exact ⟨x::a,b,by simp,congrArg (List.cons x) hp,by rw [hw,List.append_assoc]; rfl⟩
    · rintro ⟨a,b,ha,hp,hw⟩
      cases a with
      | nil => exact (ha rfl).elim
      | cons y ys =>
        obtain ⟨he,hxs⟩ := List.cons.inj hp
        subst y
        cases ys with
        | nil => exact Or.inl hw
        | cons z zs =>
          exact Or.inr ⟨z::zs,b,by simp,hxs,by rw [hw,List.append_assoc]; rfl⟩

theorem forwardCoord_lengths (s p w : List V) (h : w∈forwardCoords s p) :
    s.length<w.length ∧ w.length≤s.length+p.length := by
  obtain ⟨a,b,ha,hp,hw⟩ := (mem_forwardCoords s p w).mp h
  have hh : 0<a.length := List.length_pos_iff.mpr ha
  simp only [hp,hw,List.length_append]
  omega

theorem forwardCoords_append (s a b : List V) :
    forwardCoords s (a++b) = forwardCoords s a ∪ forwardCoords (s++a) b := by
  induction a generalizing s with
  | nil => simp [forwardCoords]
  | cons x xs ih =>
    simp only [List.cons_append,forwardCoords,ih,insert_union,List.append_assoc]
    rfl

theorem forwardCoords_append_disjoint (s a b : List V) :
    Disjoint (forwardCoords s a) (forwardCoords (s++a) b) := by
  apply disjoint_left.mpr
  intro w h1 h2
  have hh1 := (forwardCoord_lengths s a w h1).2
  have hh2 := (forwardCoord_lengths (s++a) b w h2).1
  simp only [List.length_append] at hh2
  omega

theorem forwardCoords_card (s p : List V) : (forwardCoords s p).card=p.length := by
  induction p generalizing s with
  | nil => simp [forwardCoords]
  | cons x xs ih =>
    rw [forwardCoords,card_insert_of_not_mem,ih]
    · simp
    · intro h
      have hh := (forwardCoord_lengths (s++[x]) xs (s++[x]) h).1
      omega

theorem forwardCoords_siblings (s a b : List V) (h : separateHeads a b) :
    Disjoint (forwardCoords s a) (forwardCoords s b) := by
  apply disjoint_left.mpr
  intro w ha hb
  obtain ⟨p,p',hp,ha',hw⟩ := (mem_forwardCoords s a w).mp ha
  obtain ⟨q,q',hq,hb',hw'⟩ := (mem_forwardCoords s b w).mp hb
  have he : p=q := List.append_cancel_left (hw.symm.trans hw')
  subst q
  cases p with
  | nil => exact hp rfl
  | cons x xs =>
    have ha0 : a≠[] := by rw [ha']; simp
    have hb0 : b≠[] := by rw [hb']; simp
    exact h ha0 hb0 (by simp [ha',hb'])

theorem split_at_mark_no_extra_clock (s a b : List V) :
    ((forwardCoords s a)∪(forwardCoords (s++a) b)).card=a.length+b.length := by
  rw [card_union_of_disjoint (forwardCoords_append_disjoint s a b),
    forwardCoords_card,forwardCoords_card]

/-- First marked fork: shared stem paid once, and each real outgoing arm
adds one clock per step. Swapping labels later in a host walk cannot
change this occurrence count. -/
theorem fork_support_card (s t a b : List V) (h : separateHeads a b) :
    ((forwardCoords s (t++a)) ∪ (forwardCoords s (t++b))).card =
      t.length+a.length+b.length := by
  rw [forwardCoords_append,forwardCoords_append]
  have hU (D A B : Finset (List V)) : (D∪A)∪(D∪B)=D∪(A∪B) := by
    ext z
    simp only [mem_union]
    tauto
  rw [hU]
  have hd : Disjoint (forwardCoords s t)
      (forwardCoords (s++t) a∪forwardCoords (s++t) b) := by
    apply disjoint_left.mpr
    intro w hT hAB
    rcases mem_union.mp hAB with ha | hb
    · exact disjoint_left.mp (forwardCoords_append_disjoint s t a) hT ha
    · exact disjoint_left.mp (forwardCoords_append_disjoint s t b) hT hb
  rw [card_union_of_disjoint hd,card_union_of_disjoint (forwardCoords_siblings _ _ _ h)]
  simp only [forwardCoords_card]
  omega

#print axioms mem_forwardCoords
#print axioms forwardCoords_siblings
#print axioms fork_support_card
end JSP960.CriticalQuery.Reference.Occurrence

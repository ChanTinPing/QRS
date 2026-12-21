module

public import CriticalQueryPrivateOccBirths
public import CriticalQueryTripleGenealogy
public import CriticalQueryBoundedDepthTripleLedger
@[expose] public section

/-!
# Exhaustive five-leg trie description of three marked private paths
For two marks in the FIFO live cohort and one earlier mark in their root
family, there are only three ways its path can attach: to their common
stem, to the left arm, or to the right arm. Empty legs represent marked
ancestors or simultaneous branch nodes without adding a free summation.
The next distinct label after a real branch is part of the geometry.
-/
namespace JSP960.CriticalQuery.Reference.Occurrence
variable {V : Type*} [DecidableEq V]

def separateHeads (x y : List V) : Prop :=
  x≠[] → y≠[] → x.head? ≠ y.head?

theorem split_fork_paths (x y : List V) :
    ∃ t a b, x=t++a ∧ y=t++b ∧ separateHeads a b := by
  induction x generalizing y with
  | nil =>
    exact ⟨[],[],y,rfl,rfl,fun h _ _ => h rfl⟩
  | cons h xs ih =>
    cases y with
    | nil =>
      exact ⟨[],h::xs,[],rfl,rfl,fun _ h _ => h rfl⟩
    | cons z ys =>
      by_cases he : h=z
      · subst z
        obtain ⟨t,a,b,ha,hb,hs⟩ := ih ys
        exact ⟨h::t,a,b, congrArg (List.cons h) ha, congrArg (List.cons h) hb,hs⟩
      · exact ⟨[],h::xs,z::ys,rfl,rfl,fun _ _ h => he (Option.some.inj h)⟩

omit [DecidableEq V] in
theorem head_eq_none_iff (a : List V) : a.head?=none ↔ a=[] := by
  cases a <;> simp

omit [DecidableEq V] in
theorem split_fork_nonempty_if_same_head (x y t a b : List V)
    (hx : x=t++a) (hy : y=t++b) (hsep : separateHeads a b)
    (hn : x≠[]) (he : x.head?=y.head?) : t≠[] := by
  intro ht
  subst t
  simp only [List.nil_append] at hx hy
  subst x
  subst y
  have hb : b≠[] := by
    intro h
    subst b
    exact hn ((head_eq_none_iff a).mp he)
  exact hsep hn hb he

/-- Three shapes, with up to five segments each. In the stem case the branch
from the third mark at the old fork itself must also avoid the other two
branches. In the arm cases the nonempty attachment section means that the
initial two-way split is preserved. -/
inductive ThreeShape (x y z : List V) : Prop
  | stem (pre between a b c : List V)
      (hx : x=pre++between++a) (hy : y=pre++between++b) (hz : z=pre++c)
      (hab : separateHeads a b) (hd : separateHeads c between)
      (hn : between=[] → separateHeads c a ∧ separateHeads c b)
  | left (stem pre a b c : List V)
      (hx : x=stem++pre++a) (hy : y=stem++b) (hz : z=stem++pre++c)
      (hpre : pre≠[]) (hab : separateHeads (pre++a) b) (hac : separateHeads c a)
  | right (stem pre a b c : List V)
      (hx : x=stem++a) (hy : y=stem++pre++b) (hz : z=stem++pre++c)
      (hpre : pre≠[]) (hab : separateHeads a (pre++b)) (hbc : separateHeads c b)

theorem three_shape_exhaustive (x y z : List V) : ThreeShape x y z := by
  obtain ⟨t,a,b,hx,hy,hab⟩ := split_fork_paths x y
  obtain ⟨u,c,t',hz,ht,hct⟩ := split_fork_paths z t
  by_cases hzT : t'=[]
  · subst t'
    simp only [List.append_nil] at ht
    subst t
    by_cases hc : c=[]
    · exact ThreeShape.stem u [] a b c (by simpa only [List.append_nil] using hx)
        (by simpa only [List.append_nil] using hy) hz hab hct
        (fun _ => ⟨fun h _ _ => h hc,fun h _ _ => h hc⟩)
    · by_cases ha : c.head?=a.head?
      · obtain ⟨v,cr,ar,hc',ha',hsep⟩ := split_fork_paths c a
        have hv := split_fork_nonempty_if_same_head c a v cr ar hc' ha' hsep hc ha
        exact ThreeShape.left u v ar b cr (by rw [hx,ha',List.append_assoc]) hy
          (by rw [hz,hc',List.append_assoc]) hv (ha' ▸ hab) hsep
      · by_cases hb : c.head?=b.head?
        · obtain ⟨v,cr,br,hc',hb',hsep⟩ := split_fork_paths c b
          have hv := split_fork_nonempty_if_same_head c b v cr br hc' hb' hsep hc hb
          exact ThreeShape.right u v a br cr hx (by rw [hy,hb',List.append_assoc])
            (by rw [hz,hc',List.append_assoc]) hv (hb' ▸ hab) hsep
        · exact ThreeShape.stem u [] a b c (by simpa only [List.append_nil] using hx)
            (by simpa only [List.append_nil] using hy) hz hab hct (fun _ =>
              ⟨fun _ _ => ha,fun _ _ => hb⟩)
  · exact ThreeShape.stem u t' a b c (ht ▸ hx) (ht ▸ hy) hz hab hct (fun h => (hzT h).elim)

/-- Length cancellation for the two marked live paths gives the only
time-index restriction needed by the geometric sum, for every shape.
The free length can always be the arm not split by the third mark. -/
theorem three_shape_has_pinned_arm (x y z : List V)
    (hxy : Int.natAbs ((x.length:ℤ)-y.length)≤1) :
    (∃ pre m a b c : List V, x=pre++m++a ∧ y=pre++m++b ∧ z=pre++c ∧
      TripleGenealogy.depthBand (-(b.length:ℤ)) a.length) ∨
    (∃ stem pre a b c : List V, x=stem++pre++a ∧ y=stem++b ∧ z=stem++pre++c ∧
      TripleGenealogy.depthBand (-((pre.length:ℤ)+a.length)) b.length) ∨
    (∃ stem pre a b c : List V, x=stem++a ∧ y=stem++pre++b ∧ z=stem++pre++c ∧
      TripleGenealogy.depthBand (-((pre.length:ℤ)+b.length)) a.length) := by
  have hxy' : -1≤(x.length:ℤ)-y.length ∧ (x.length:ℤ)-y.length≤1 := by omega
  rcases three_shape_exhaustive x y z with
    ⟨pre,m,a,b,c,hx,hy,hz,_,_,_⟩ | ⟨t,pre,a,b,c,hx,hy,hz,_,_,_⟩ |
      ⟨t,pre,a,b,c,hx,hy,hz,_,_,_⟩
  · refine Or.inl ⟨pre,m,a,b,c,hx,hy,hz,?_⟩
    simp only [hx,hy,List.length_append,Nat.cast_add,TripleGenealogy.depthBand] at *
    omega
  · refine Or.inr (Or.inl ⟨t,pre,a,b,c,hx,hy,hz,?_⟩)
    simp only [hx,hy,List.length_append,Nat.cast_add,TripleGenealogy.depthBand] at *
    omega
  · refine Or.inr (Or.inr ⟨t,pre,a,b,c,hx,hy,hz,?_⟩)
    simp only [hx,hy,List.length_append,Nat.cast_add,TripleGenealogy.depthBand] at *
    omega

#print axioms three_shape_exhaustive
#print axioms three_shape_has_pinned_arm
end JSP960.CriticalQuery.Reference.Occurrence

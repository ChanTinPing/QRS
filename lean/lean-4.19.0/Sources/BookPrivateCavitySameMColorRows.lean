module

public import BookPrivateCavitySameMColorRootParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*}

def rowOK (A : V→V→Bool) (l r : V→Bool) : Prop :=
  ∀ x y, A x y=true → (l x && l y)=false ∧ (r x && r y)=false

def switchedLeft (l r s : V→Bool) (x : V) : Bool := if s x then l x else r x

def switchedRight (l r s : V→Bool) (x : V) : Bool := if s x then r x else l x

theorem switch_keeps_shared (l r s : V→Bool) (x : V) :
    (switchedLeft l r s x && switchedRight l r s x)=(l x && r x) := by
  cases h : s x <;> simp [switchedLeft,switchedRight,h,Bool.and_comm]

theorem switch_keeps_tip_sum (l r s : V→Bool) (x : V) :
    (if switchedLeft l r s x then (1:ℕ) else 0) +
      (if switchedRight l r s x then (1:ℕ) else 0) =
      (if l x then (1:ℕ) else 0)+(if r x then (1:ℕ) else 0) := by
  cases h : s x <;> simp [switchedLeft,switchedRight,h,Nat.add_comm]

theorem switch_rows_local_iff (A : V→V→Bool) (l r s : V→Bool) (h0 : rowOK A l r) :
    rowOK A (switchedLeft l r s) (switchedRight l r s) ↔
      ∀ x y,A x y=true → l x≠r x → l y≠r y → s x=s y := by
  constructor
  · intro h x y hxy _ _
    have ha := h x y hxy
    have hb := h0 x y hxy
    unfold switchedLeft switchedRight at ha
    by_cases he : s x=s y
    · exact he
    · cases hlx : l x <;> cases hrx : r x <;> cases hly : l y <;> cases hry : r y <;>
        cases hsx : s x <;> cases hsy : s y <;> simp_all
  · intro h x y hxy
    have hh := h x y hxy
    have hb := h0 x y hxy
    unfold switchedLeft switchedRight
    cases hlx : l x <;> cases hrx : r x <;> cases hly : l y <;> cases hry : r y <;>
      cases hsx : s x <;> cases hsy : s y <;> simp_all

theorem switch_rows_of_component (A : V→V→Bool) (l r : V→Bool) (h0 : rowOK A l r)
    {I : Type*} (comp : V→I) (s : I→Bool)
    (hcomp : ∀ x y,A x y=true → l x≠r x → l y≠r y → comp x=comp y) :
    rowOK A (switchedLeft l r (s ∘ comp)) (switchedRight l r (s ∘ comp)) := by
  apply (switch_rows_local_iff A l r _ h0).mpr
  intro x y hxy hx hy
  exact congrArg s (hcomp x y hxy hx hy)

def rowShape (l r : V→Bool) (x : V) : ℕ :=
  (if l x then 1 else 0)+(if r x then 1 else 0)

def orientationOf (l l' : V→Bool) (x : V) : Bool := l x == l' x

theorem rows_reconstruct_of_shape (l r l' r' : V→Bool)
    (hs : ∀ x,rowShape l' r' x=rowShape l r x) :
    switchedLeft l r (orientationOf l l')=l' ∧ switchedRight l r (orientationOf l l')=r' := by
  constructor
  all_goals
    funext x
    have h := hs x
    unfold rowShape at h
    simp only [switchedLeft,switchedRight,orientationOf]
    rcases Bool.eq_false_or_eq_true (l x) with hl|hl <;>
      rcases Bool.eq_false_or_eq_true (r x) with hr|hr <;>
      rcases Bool.eq_false_or_eq_true (l' x) with hl'|hl' <;>
      rcases Bool.eq_false_or_eq_true (r' x) with hr'|hr' <;> simp_all

def exclusiveEdge (A : V→V→Bool) (l r : V→Bool) (x y : V) : Prop :=
  A x y=true ∧ l x≠r x ∧ l y≠r y

theorem orientation_constant_on_path (A : V→V→Bool) (l r s : V→Bool)
    (h : ∀ x y,exclusiveEdge A l r x y → s x=s y) {x y : V}
    (hxy : Relation.ReflTransGen (exclusiveEdge A l r) x y) : s x=s y := by
  induction hxy with
  | refl => rfl
  | tail _ htail ih => exact ih.trans (h _ _ htail)

end JSP960.BookPrivateCavity.SameM

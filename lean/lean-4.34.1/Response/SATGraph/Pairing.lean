module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
@[expose] public section

/-!
# Cutting and attaching a block of sockets

A pairing below is an *unlabelled set of edges on labelled sockets*: neither
an ordering of the edges nor an orientation is part of an outcome.  In
particular an orbit fixed by the reversal does not carry an artificial bit.
For SAT one includes the side of the bipartition in the alphabet.

The index type `J` consists of the sockets to be attached.  At a cavity root
one takes all positions except the reported position.  A hole at that position
is deterministic and carries no choice of its partner.
-/

noncomputable section
namespace Response.SATGraph

open Sum

variable {A S J : Type*}

/-- A partial matching, with a prescribed reversal of symbols across each edge. -/
structure Pairing (rev : A → A) (w : S → A) where
  adj : S → S → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x
  unique : ∀ {x y z}, adj x y → adj x z → y = z
  typed : ∀ {x y}, adj x y → w y = rev (w x)

namespace Pairing

variable {rev : A → A} {w : S → A} {v : J → A}

theorem ext {P Q : Pairing rev w} (h : ∀ x y, P.adj x y ↔ Q.adj x y) : P = Q := by
  have e : P.adj = Q.adj := funext fun x => funext fun y => propext (h x y)
  cases P
  cases Q
  congr

def Hole (P : Pairing rev w) (x : S) : Prop := ∀ y, ¬ P.adj x y

/-- Distinct fresh sockets must choose distinct compatible, *unused* sockets. -/
structure Attachment (P : Pairing rev w) (v : J → A) where
  old : J → S
  inj : Function.Injective old
  unused : ∀ j, P.Hole (old j)
  label : ∀ j, w (old j) = rev (v j)

theorem Attachment.ext {P : Pairing rev w} {a b : Attachment P v}
    (h : ∀ j, a.old j = b.old j) : a = b := by
  have e := funext h
  cases a
  cases b
  congr

/-- Every fresh socket goes to an old socket. Neither an ordering of requests
nor an ordering of the surviving holes is retained. -/
def External (Q : Pairing rev (Sum.elim w v)) : Prop :=
  ∀ j, ∃ x, Q.adj (inr j) (inl x)

def cut (Q : Pairing rev (Sum.elim w v)) : Pairing rev w where
  adj x y := Q.adj (inl x) (inl y)
  symm := Q.symm
  loopless x := Q.loopless (inl x)
  unique h h' := inl.inj (Q.unique h h')
  typed h := Q.typed h

def links (Q : Pairing rev (Sum.elim w v)) (e : Q.External) :
    Attachment Q.cut v where
  old j := (e j).choose
  inj := by
    intro j k h
    have a := (e j).choose_spec
    change (e j).choose = (e k).choose at h
    rw [h] at a
    exact inr.inj (Q.unique (Q.symm a) (Q.symm (e k).choose_spec))
  unused j y h := by
    have bad := Q.unique (Q.symm (e j).choose_spec) h
    cases bad
  label j := Q.typed (e j).choose_spec

def joined (P : Pairing rev w) (a : Attachment P v) : S ⊕ J → S ⊕ J → Prop
  | inl x, inl y => P.adj x y
  | inl x, inr j => a.old j = x
  | inr j, inl x => a.old j = x
  | inr _, inr _ => False

/-- The genuine enlarged matching, including the reverse incidence at
every newly used old hole. -/
def attach (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) : Pairing rev (Sum.elim w v) where
  adj := P.joined a
  symm := by
    intro x y h
    cases x <;> cases y
    · exact P.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (x | j)
    · exact P.loopless x
    · exact id
  unique := by
    intro x y z hy hz
    cases x <;> cases y <;> cases z <;> simp only [joined] at hy hz
    · exact congrArg inl (P.unique hy hz)
    · rw [← hz] at hy
      exact False.elim (a.unused _ _ hy)
    · rw [← hy] at hz
      exact False.elim (a.unused _ _ hz)
    · exact congrArg inr (a.inj (hy.trans hz.symm))
    · exact congrArg inl (hy.symm.trans hz)
  typed := by
    intro x y h
    cases x <;> cases y <;> simp only [joined] at h
    · exact P.typed h
    · rename_i x j
      subst x
      exact ((congrArg rev (a.label j)).trans (hr (v j))).symm
    · rename_i j x
      subst x
      exact a.label j

theorem attach_external (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) : (P.attach a hr).External :=
  fun j => ⟨a.old j, rfl⟩

theorem cut_attach (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) : (P.attach a hr).cut = P := rfl

theorem links_attach (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) :
    (P.attach a hr).links (P.attach_external a hr) = a := by
  apply Attachment.ext
  intro j
  exact ((P.attach_external a hr j).choose_spec :
    a.old j = (P.attach_external a hr j).choose).symm

theorem attach_cut (Q : Pairing rev (Sum.elim w v)) (e : Q.External)
    (hr : Function.Involutive rev) : Q.cut.attach (Q.links e) hr = Q := by
  apply ext
  rintro (x | j) (y | k)
  · exact Iff.rfl
  · change (e k).choose = x ↔ _
    exact ⟨fun h => h ▸ Q.symm (e k).choose_spec,
      fun h => inl.inj (Q.unique (e k).choose_spec (Q.symm h))⟩
  · change (e j).choose = y ↔ _
    exact ⟨fun h => h ▸ (e j).choose_spec,
      fun h => inl.inj (Q.unique (e j).choose_spec h)⟩
  · change False ↔ _
    constructor
    · exact False.elim
    · intro h
      cases Q.unique (e j).choose_spec h

/-- The two samplers have identical outcome spaces.  The left-hand side is
a dependent sum, not an independent choice of a base and an attachment. -/
def blockEquiv (hr : Function.Involutive rev) (w : S → A) (v : J → A) :
    (Σ P : Pairing rev w, Attachment P v) ≃
      {Q : Pairing rev (Sum.elim w v) // Q.External} where
  toFun p := ⟨p.1.attach p.2 hr, p.1.attach_external p.2 hr⟩
  invFun q := ⟨q.1.cut, q.1.links q.2⟩
  left_inv := by
    rintro ⟨P,a⟩
    exact congrArg (fun b : Attachment P v => (⟨P,b⟩ : Σ R : Pairing rev w, Attachment R v))
      (P.links_attach a hr)
  right_inv q := Subtype.ext (q.1.attach_cut q.2 hr)

theorem hole_attach (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) (x : S) :
    (P.attach a hr).Hole (inl x) ↔ P.Hole x ∧ ∀ j, a.old j ≠ x := by
  constructor
  · intro h
    exact ⟨fun y => h (inl y), fun j => h (inr j)⟩
  · rintro ⟨ho, hn⟩ (y | j)
    · exact ho y
    · exact hn j

end Pairing
end Response.SATGraph

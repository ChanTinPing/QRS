module

public import Response.ERLower.SingleDeck
public import Response.ERLower.OrderLens
@[expose] public section

/-! Canonical names for reversal orbits.  Choosing a name is
independent of the word and of all physical pairing choices. -/
open scoped Classical
open Fintype Finset Equiv Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {A : Type} [Fintype A] (rev : A → A)

abbrev ReversalClass := {a : A // Fintype.equivFin A a≤Fintype.equivFin A (rev a)}

def canonical (hr : Function.Involutive rev) (a : A) : ReversalClass rev :=
  if h : Fintype.equivFin A a≤Fintype.equivFin A (rev a) then ⟨a,h⟩
  else ⟨rev a,by rw [hr]; exact (lt_of_not_ge h).le⟩

theorem canonical_rev (hr : Function.Involutive rev) (a : A) :
    canonical rev hr (rev a)=canonical rev hr a := by
  apply Subtype.ext
  unfold canonical
  by_cases h : Fintype.equivFin A a≤Fintype.equivFin A (rev a)
  · rw [dite_eq_left h]
    by_cases h' : Fintype.equivFin A (rev a)≤Fintype.equivFin A (rev (rev a))
    · rw [dite_eq_left h']
      rw [hr] at h'
      exact (Fintype.equivFin A).injective (le_antisymm h' h)
    · rw [dite_eq_right h']
      exact hr a
  · rw [dite_eq_right h]
    have h' : Fintype.equivFin A (rev a)≤Fintype.equivFin A (rev (rev a)) := by
      rw [hr]; exact (lt_of_not_ge h).le
    rw [dite_eq_left h']

theorem canonical_rep (hr : Function.Involutive rev) (c : ReversalClass rev) (b : Bool) :
    canonical rev hr (endLabel (rev:=rev) Subtype.val c b)=c := by
  cases b
  · apply Subtype.ext
    change (canonical rev hr c.val).val=c.val
    unfold canonical
    rw [dite_eq_left c.property]
  · change canonical rev hr (rev c.val)=c
    rw [canonical_rev]
    apply Subtype.ext
    unfold canonical
    rw [dite_eq_left c.property]

theorem canonical_separated (hr : Function.Involutive rev) :
    Separated (rev:=rev) (fun a : ReversalClass rev => a.val) := by
  intro a b u v e
  exact (canonical_rep rev hr a u).symm.trans
    ((congrArg (canonical rev hr) e).trans (canonical_rep rev hr b v))

variable {J S : Type} [Fintype J] [Fintype S]
  (r : J → A) (tag : S → A) (hr : Function.Involutive rev)

def canonicalLens :
    OrderLens rev r (fun j => (canonical rev hr (r j)).val) := by
  let flipped (j : J) := decide (¬ Fintype.equivFin A (r j)≤Fintype.equivFin A (rev (r j)))
  have h : flipLabel (rev:=rev) r flipped=(fun j => (canonical rev hr (r j)).val) := by
    funext j
    by_cases hj : Fintype.equivFin A (r j)≤Fintype.equivFin A (rev (r j))
    · simp [flipLabel,flipped,canonical,hj]
    · simp [flipLabel,flipped,canonical,hj]
  rw [←h]
  exact flipLens r flipped hr

theorem canonical_deck_law (fit : ∀ a : ReversalClass rev,
    singleCounts (canonical rev hr ∘ r) a ≤ singleCap (rev:=rev) tag Subtype.val a)
    (f : Pairing rev tag → ℝ) :
    letI : Nonempty (BlankOrder rev tag r) :=
      ⟨(canonicalLens rev r hr).inv (blank rev tag)
        (onDeckOrders tag Subtype.val hr (canonical_separated rev hr)
           (canonical rev hr ∘ r) fit)⟩
    avg (uniform (BlankOrder rev tag r)) (fun d => f (sewBlank hr d)) =
      deckValue (singleDeck tag Subtype.val (canonical_separated rev hr))
        (singleCounts (canonical rev hr ∘ r))
        (singleDeck_compatible tag Subtype.val hr (canonical_separated rev hr)) f := by
  let d : (blank rev tag).Order (fun j => (canonical rev hr (r j)).val) :=
    onDeckOrders tag Subtype.val hr (canonical_separated rev hr) (canonical rev hr ∘ r) fit
  letI : Nonempty ((blank rev tag).Order (fun j => (canonical rev hr (r j)).val)) := ⟨d⟩
  let e := canonicalLens rev r hr
  letI : Nonempty ((blank rev tag).Order r) := ⟨e.inv (blank rev tag) d⟩
  exact (e.avg_same (blank rev tag) hr f).symm.trans
    (single_uniform_requests tag Subtype.val hr (canonical_separated rev hr)
      (canonical rev hr ∘ r) fit f)

end Response.ERLower

#print axioms Response.ERLower.canonical_deck_law

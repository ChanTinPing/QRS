module

public import Response.SATGraph.Census
public import Mathlib.Data.Fintype.Perm
@[expose] public section

/-! Quotient counting for actual typed, unoriented partial pairings.
The fixed inventory is a word on physical sockets, not an additional random draw. -/

open scoped Classical
open Equiv Fintype
noncomputable section
namespace Response.ERLower.PairingOrbit
open Response.SATGraph

variable {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}

abbrev Fibre (w : S → A) (s : A) := {x // w x = s}
abbrev LabelPerm (w : S → A) := {e : Perm S // ∀ x, w (e x) = w x}

omit [Fintype S] [Fintype A] in
theorem label_symm (e : LabelPerm w) (x : S) : w (e.val.symm x) = w x := by
  simpa only [Equiv.apply_symm_apply] using (e.property (e.val.symm x)).symm

def fibreAction (e : LabelPerm w) (s : A) : Perm (Fibre w s) :=
  Equiv.subtypeEquiv e.val (by intro x; rw [e.property x])

def spliceMap (f : ∀ s, Perm (Fibre w s)) (x : S) : S :=
  (f (w x) ⟨x,rfl⟩).val

omit [Fintype S] [Fintype A] in
theorem splice_label (f : ∀ s, Perm (Fibre w s)) (x : S) :
    w (spliceMap f x) = w x := (f (w x) ⟨x,rfl⟩).property

omit [Fintype S] [Fintype A] in
theorem splice_at (f : ∀ s, Perm (Fibre w s)) (s : A) (x : Fibre w s) :
    spliceMap f x.val = (f s x).val := by
  obtain ⟨x,hx⟩ := x
  subst s
  rfl

def splice (f : ∀ s, Perm (Fibre w s)) : LabelPerm w :=
 ⟨{ toFun := spliceMap f
    invFun := spliceMap (fun s => (f s).symm)
    left_inv := by
      intro x
      change spliceMap (fun s => (f s).symm) (f (w x) ⟨x,rfl⟩).val = x
      rw [splice_at _ (w x) (f (w x) ⟨x,rfl⟩), Equiv.symm_apply_apply]
    right_inv := by
      intro x
      change spliceMap f ((f (w x)).symm ⟨x,rfl⟩).val = x
      rw [splice_at _ (w x) ((f (w x)).symm ⟨x,rfl⟩), Equiv.apply_symm_apply] },
  splice_label f⟩

def labelPermEquiv (w : S → A) : LabelPerm w ≃ (∀ s, Perm (Fibre w s)) where
  toFun e := fibreAction e
  invFun := splice
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv f := by
    funext s
    apply Equiv.ext
    intro x
    exact Subtype.ext (splice_at f s x)

theorem card_labelPerm (w : S → A) :
    card (LabelPerm w) = ∏ s, (card (Fibre w s)).factorial := by
  rw [card_congr (labelPermEquiv w),card_pi]
  exact Finset.prod_congr rfl (fun _ _ => card_perm)

def move (P : Pairing rev w) (e : LabelPerm w) : Pairing rev w where
  adj x y := P.adj (e.val.symm x) (e.val.symm y)
  symm := P.symm
  loopless x := P.loopless _
  unique h t := e.val.symm.injective (P.unique h t)
  typed := by
    intro x y h
    have hh : P.adj (e.val.symm x) (e.val.symm y) := h
    simpa only [label_symm] using P.typed hh

omit [Fintype S] [Fintype A] in
theorem move_mate (P : Pairing rev w) (e : LabelPerm w) (x : S) :
    (move P e).mate (e.val x) = e.val (P.mate x) := by
  by_cases hx : P.Hole x
  · rw [P.mate_hole hx]
    apply Pairing.mate_hole
    intro y hy
    apply hx (e.val.symm y)
    simpa only [move, Equiv.symm_apply_apply] using hy
  · apply Pairing.mate_of_adj
    simpa only [move,Equiv.symm_apply_apply] using P.adj_mate hx

omit [Fintype S] [Fintype A] in
theorem move_iff (P Q : Pairing rev w) (e : LabelPerm w) :
    move P e = Q ↔ ∀ x, e.val (P.mate x) = Q.mate (e.val x) := by
  constructor
  · intro h x
    exact (move_mate P e x).symm.trans (h ▸ rfl)
  · intro h
    apply Pairing.ext
    intro x y
    obtain ⟨x,rfl⟩ := e.val.surjective x
    obtain ⟨y,rfl⟩ := e.val.surjective y
    simp only [move, Equiv.symm_apply_apply, P.adj_iff, Q.adj_iff, ← h,
      e.val.injective.eq_iff]
    exact and_congr_right fun _ => (not_congr e.val.injective.eq_iff).symm

abbrev Into (P Q : Pairing rev w) :=
  {e : LabelPerm w // ∀ x, e.val (P.mate x) = Q.mate (e.val x)}

def toPool (hr : Function.Involutive rev) (P : Pairing rev w) (e : LabelPerm w) : Pairing.Pool rev w P.stock :=
  ⟨move P e, ((P.stock_iff (move P e) hr).2 ⟨e.val,e.property,(move_iff P _ e).1 rfl⟩).symm⟩

def intoEquiv (hr : Function.Involutive rev) (P : Pairing rev w) :
    LabelPerm w ≃ (Σ Q : Pairing.Pool rev w P.stock, Into P Q.val) where
  toFun e := ⟨toPool hr P e, ⟨e,(move_iff P _ e).1 rfl⟩⟩
  invFun f := f.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨Q,g⟩
    obtain ⟨e,he⟩ := g
    have h : toPool hr P e = Q := Subtype.ext ((move_iff P _ e).2 he)
    cases h
    rfl

/-- The number of type-preserving isomorphisms between two matchings with
the same hole stock is the number of automorphisms of either. -/
def intoAuto (P Q : Pairing rev w) (c : Into P Q) : Into P P ≃ Into P Q where
  toFun e := ⟨⟨e.val.val.trans c.val.val,fun x => (c.val.property _).trans (e.val.property x)⟩,
    fun x => by rw [Equiv.trans_apply,Equiv.trans_apply,e.property,c.property]⟩
  invFun e := ⟨⟨e.val.val.trans c.val.val.symm,fun x => (label_symm c.val _).trans (e.val.property x)⟩,
    fun x => c.val.val.injective (by
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
      calc
        _ = Q.mate (e.val.val x) := e.property x
        _ = _ := by
          simpa only [Equiv.apply_symm_apply] using
            (c.property (c.val.val.symm (e.val.val x))).symm)⟩
  left_inv _ := Subtype.ext (Subtype.ext (Equiv.ext (by simp)))
  right_inv _ := Subtype.ext (Subtype.ext (Equiv.ext (by simp)))

theorem orbit_mul_stabilizer (hr : Function.Involutive rev) (P : Pairing rev w) :
    card (Pairing.Pool rev w P.stock) * card (Into P P) =
      ∏ s, (card (Fibre w s)).factorial := by
  rw [← card_labelPerm w,card_congr (intoEquiv hr P),card_sigma]
  calc
    _ = ∑ _ : Pairing.Pool rev w P.stock, card (Into P P) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Q _
      obtain ⟨e,h,j⟩ := P.conjugate Q.val hr Q.property.symm
      exact card_congr (intoAuto P Q.val ⟨⟨e,h⟩,j⟩)

end Response.ERLower.PairingOrbit

#print axioms Response.ERLower.PairingOrbit.orbit_mul_stabilizer

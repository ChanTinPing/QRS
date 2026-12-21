module

public import Response.SATGraph.Census
public import Response.SATGraph.Uniform
@[expose] public section

/-!
# Forgetting the order and orientation of the pairs

On `Fin m × Bool`, matching successive pairs after a uniform permutation has
the uniform law on actual unoriented perfect matchings.  The proof uses the
classification of the physical matchings; it never assumes that representatives
of the same edge set are equally numerous.
-/

open scoped Classical
open Fintype Equiv Response.ER.Probe
noncomputable section
namespace Response.SATGraph

abbrev Slots (m : ℕ) := Fin m × Bool
abbrev FullPairing (m : ℕ) :=
  Pairing.Pool (id : Unit → Unit) (fun _ : Slots m => ()) (fun _ => 0)

variable {m : ℕ}

def reverseSlot (i : Slots m) : Slots m := (i.1,!i.2)

theorem reverse_twice (i : Slots m) : reverseSlot (reverseSlot i) = i := by
  simp [reverseSlot]

theorem reverse_ne (i : Slots m) : i ≠ reverseSlot i := by
  rintro h
  have t := congrArg Prod.snd h
  simp [reverseSlot] at t

def permMate (e : Perm (Slots m)) (x : Slots m) := e (reverseSlot (e.symm x))

theorem permMate_twice (e : Perm (Slots m)) (x : Slots m) :
    permMate e (permMate e x) = x := by simp [permMate, reverse_twice]

theorem permMate_ne (e : Perm (Slots m)) (x : Slots m) : permMate e x ≠ x := by
  intro h
  have t := congrArg e.symm h
  rw [permMate, e.symm_apply_apply] at t
  exact reverse_ne _ t.symm

theorem Pairing.stock_zero {S A : Type} [Fintype S] {w : S → A} {rev : A → A}
    (P : Pairing rev w) (h : ∀ x, ∃ y, P.adj x y) : P.stock = fun _ => 0 := by
  funext s
  apply card_eq_zero_iff.mpr
  exact ⟨fun x => x.property.2 _ (h x.val).choose_spec⟩

def pairingFromPerm (e : Perm (Slots m)) : FullPairing m := by
  let P : Pairing (id : Unit → Unit) (fun _ : Slots m => ()) :=
    { adj := fun x y => permMate e x = y
      symm := by intro x y h; rw [← h, permMate_twice]
      loopless := permMate_ne e
      unique := fun h t => h.symm.trans t
      typed := fun _ => rfl }
  exact ⟨P, P.stock_zero fun x => ⟨permMate e x,rfl⟩⟩

instance fullNonempty : Nonempty (FullPairing m) := ⟨pairingFromPerm (Equiv.refl _)⟩

theorem mate_from_perm (e : Perm (Slots m)) (x : Slots m) :
    (pairingFromPerm e).val.mate x = permMate e x :=
  (pairingFromPerm e).val.mate_of_adj rfl

theorem full_ext {P Q : FullPairing m} (h : ∀ x, P.val.mate x = Q.val.mate x) :
    P = Q := by
  apply Subtype.ext
  apply Pairing.ext
  intro x y
  rw [P.val.adj_iff, Q.val.adj_iff, h]

theorem move_mates (e g : Perm (Slots m)) (x : Slots m) :
    (pairingFromPerm (e.trans g)).val.mate (g x) = g ((pairingFromPerm e).val.mate x) := by
  simp only [mate_from_perm,permMate,trans_apply,symm_trans_apply,g.symm_apply_apply]

theorem fibre_equiv (P Q : FullPairing m) :
    Nonempty ({e // pairingFromPerm e = P} ≃ {e // pairingFromPerm e = Q}) := by
  obtain ⟨g,_,hg⟩ := Pairing.conjugate P.val Q.val (fun _ => rfl)
    (P.property.trans Q.property.symm)
  let f : Perm (Slots m) ≃ Perm (Slots m) :=
    { toFun e := e.trans g
      invFun e := e.trans g.symm
      left_inv := by intro e; apply Equiv.ext; intro x; simp
      right_inv := by intro e; apply Equiv.ext; intro x; simp }
  refine ⟨Equiv.subtypeEquiv f ?_⟩
  intro e
  change pairingFromPerm e = P ↔ pairingFromPerm (e.trans g) = Q
  constructor
  · intro h
    refine full_ext (fun y => ?_)
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [move_mates,h,hg]
  · intro h
    refine full_ext (fun x => g.injective ?_)
    rw [← move_mates,h,hg]

theorem uniform_quotient {X Z : Type} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (g : X → Z)
    (h : ∀ z z' : Z, Nonempty ({x // g x = z} ≃ {x // g x = z'})) (f : Z → ℝ) :
    avg (uniform X) (fun x => f (g x)) = avg (uniform Z) f :=
  uniform_image g (fun z z' => card_congr (h z z').some) f

theorem uniform_full (f : FullPairing m → ℝ) :
    avg (uniform (Perm (Fin m × Bool))) (fun e => f (pairingFromPerm e)) =
      avg (uniform (FullPairing m)) f :=
  uniform_quotient pairingFromPerm fibre_equiv f

end Response.SATGraph

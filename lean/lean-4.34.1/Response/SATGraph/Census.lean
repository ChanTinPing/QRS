module

public import Response.SATGraph.Supply
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

/-!
# Classification by the remaining stock

With the words fixed, two compatible matchings are conjugate by a
symbol-preserving permutation if and only if they have the same stock.
For a nontrivial reversal orbit we represent an edge by its endpoint of
smaller symbol; for a fixed symbol we break the tie using socket names.
Only the choice of representatives uses these auxiliary orders.
-/

open scoped Classical
open Sum Fintype
noncomputable section
namespace Response.SATGraph.Pairing

variable {S A : Type*} {rev : A → A} {w : S → A}

def mate (P : Pairing rev w) (x : S) : S :=
  if h : ∃ y, P.adj x y then h.choose else x

theorem mate_of_adj (P : Pairing rev w) {x y : S} (h : P.adj x y) :
    P.mate x = y := by
  have e : ∃ y, P.adj x y := ⟨y,h⟩
  rw [mate, dite_eq_left e]
  exact P.unique e.choose_spec h

theorem adj_mate (P : Pairing rev w) {x : S} (h : ¬ P.Hole x) :
    P.adj x (P.mate x) := by
  have e : ∃ y, P.adj x y := not_forall_not.mp h
  rw [mate, dite_eq_left e]
  exact e.choose_spec

theorem mate_hole (P : Pairing rev w) {x : S} (h : P.Hole x) :
    P.mate x = x := dite_eq_right (not_exists.mpr h)

theorem adj_iff (P : Pairing rev w) (x y : S) :
    P.adj x y ↔ P.mate x = y ∧ x ≠ y := by
  refine ⟨fun h => ⟨P.mate_of_adj h, fun he => P.loopless x (he ▸ h)⟩,?_⟩
  rintro ⟨rfl,h⟩
  exact P.adj_mate (fun e => h (P.mate_hole e).symm)

theorem mate_mate (P : Pairing rev w) (x : S) : P.mate (P.mate x) = x := by
  by_cases h : P.Hole x
  · rw [P.mate_hole h, P.mate_hole h]
  exact P.mate_of_adj (P.symm (P.adj_mate h))

theorem mate_inj (P : Pairing rev w) : Function.Injective P.mate :=
  (show Function.Involutive P.mate from P.mate_mate).injective

variable [Fintype S] [Fintype A]

def First (P : Pairing rev w) (x : S) : Prop :=
  equivFin A (w x) < equivFin A (w (P.mate x)) ∨
  w x = w (P.mate x) ∧ equivFin S x < equivFin S (P.mate x)

theorem occupied (P : Pairing rev w) {x : S} (h : P.First x) : ¬ P.Hole x := by
  intro e
  simp [First, P.mate_hole e] at h

theorem not_both (P : Pairing rev w) {x : S} (h : P.First x) : ¬ P.First (P.mate x) := by
  unfold First at *
  rw [P.mate_mate]
  rintro (h' | ⟨he,h'⟩)
  · rcases h with h | ⟨he,_⟩
    · exact (not_lt_of_ge h.le) h'
    · rw [he] at h'
      exact lt_irrefl _ h'
  · rcases h with h | ⟨_,h⟩
    · rw [he] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge h.le) h'

theorem one_first (P : Pairing rev w) {x : S} (h : ¬ P.Hole x) :
    P.First x ∨ P.First (P.mate x) := by
  unfold First
  rw [P.mate_mate]
  rcases lt_trichotomy (equivFin A (w x)) (equivFin A (w (P.mate x))) with ha|ha|ha
  · exact .inl (.inl ha)
  · have he := (equivFin A).injective ha
    have hne : equivFin S x ≠ equivFin S (P.mate x) := fun h' =>
      ((P.adj_iff _ _).mp (P.adj_mate h)).2 ((equivFin S).injective h')
    rcases lt_or_gt_of_ne hne with h1|h1
    · exact .inl (.inr ⟨he,h1⟩)
    · exact .inr (.inr ⟨he.symm,h1⟩)
  · exact .inr (.inl ha)

abbrev Root (P : Pairing rev w) (s : A) := {x // w x = s ∧ P.First x}

def roots (P : Pairing rev w) (s : A) := card (P.Root s)

abbrev Parts (P : Pairing rev w) (s : A) :=
  P.Supply s ⊕ P.Root s ⊕ P.Root (rev s)

def point (P : Pairing rev w) (hr : Function.Involutive rev) (s : A) :
    P.Parts s → {x // w x = s}
  | inl x => ⟨x.val,x.property.1⟩
  | inr (inl x) => ⟨x.val,x.property.1⟩
  | inr (inr x) => ⟨P.mate x.val, by
      rw [P.typed (P.adj_mate (P.occupied x.property.2)), x.property.1, hr]⟩

theorem point_bijective (P : Pairing rev w) (hr : Function.Involutive rev) (s : A) :
    Function.Bijective (P.point hr s) := by
  have occ (x : P.Root (rev s)) : ¬ P.Hole (P.mate x.val) :=
    fun h => h _ (P.symm (P.adj_mate (P.occupied x.property.2)))
  constructor
  · rintro (x | x | x) (y | y | y) e <;>
      have h := congrArg Subtype.val e <;> simp only [point] at h
    · exact congrArg inl (Subtype.ext h)
    · exact False.elim (P.occupied y.property.2 (h ▸ x.property.2))
    · exact False.elim (occ y (h ▸ x.property.2))
    · exact False.elim (P.occupied x.property.2 (h.symm ▸ y.property.2))
    · exact congrArg (fun z => inr (inl z)) (Subtype.ext h)
    · exact False.elim (P.not_both y.property.2 (h ▸ x.property.2))
    · exact False.elim (occ x (h.symm ▸ y.property.2))
    · exact False.elim (P.not_both x.property.2 (h.symm ▸ y.property.2))
    · exact congrArg (fun z => inr (inr z)) (Subtype.ext (P.mate_inj h))
  · rintro ⟨x,hx⟩
    by_cases h : P.Hole x
    · exact ⟨inl ⟨x,hx,h⟩,rfl⟩
    rcases P.one_first h with t|t
    · exact ⟨inr (inl ⟨x,hx,t⟩),rfl⟩
    · exact ⟨inr (inr ⟨P.mate x,(P.typed (P.adj_mate h)).trans (congrArg rev hx),t⟩),
        Subtype.ext (P.mate_mate x)⟩

def pieces (P : Pairing rev w) (hr : Function.Involutive rev) (s : A) :
    P.Parts s ≃ {x // w x = s} := Equiv.ofBijective _ (P.point_bijective hr s)

theorem accounting (P : Pairing rev w) (hr : Function.Involutive rev) (s : A) :
    P.stock s + (P.roots s + P.roots (rev s)) = card {x // w x = s} := by
  have h := card_congr (P.pieces hr s)
  rw [card_sum, card_sum] at h
  exact h

theorem no_larger (P : Pairing rev w) {s : A}
    (h : equivFin A (rev s) < equivFin A s) : P.roots s = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun x => ?_⟩
  have e := P.typed (P.adj_mate (P.occupied x.property.2))
  have v := x.property.2
  unfold First at v
  rw [e,x.property.1] at v
  rcases v with a | ⟨a,_⟩
  · exact (not_lt_of_ge h.le) a
  · exact (ne_of_lt h) (congrArg _ a.symm)

theorem roots_eq (P Q : Pairing rev w) (hr : Function.Involutive rev)
    (h : P.stock = Q.stock) (s : A) : P.roots s = Q.roots s := by
  have e := (P.accounting hr s).trans (Q.accounting hr s).symm
  rw [h] at e
  have hh := Nat.add_left_cancel e
  rcases lt_trichotomy (equivFin A (rev s)) (equivFin A s) with a|a|a
  · rw [P.no_larger a, Q.no_larger a]
  · rw [(equivFin A).injective a] at hh
    omega
  · have b : equivFin A (rev (rev s)) < equivFin A (rev s) := by rw [hr]; exact a
    rwa [P.no_larger b, Q.no_larger b, Nat.add_zero, Nat.add_zero] at hh

/-- Orient each edge once.  The second bit tells which end to read.
The auxiliary orientation is discarded when we return to physical slots. -/
abbrev Coord (P : Pairing rev w) := Σ s, P.Supply s ⊕ P.Root s × Bool

def read (P : Pairing rev w) : P.Coord → S
  | ⟨_, inl x⟩ => x.val
  | ⟨_, inr (x,false)⟩ => x.val
  | ⟨_, inr (x,true)⟩ => P.mate x.val

theorem read_bijective (P : Pairing rev w) : Function.Bijective P.read := by
  have occ {s} (x : P.Root s) : ¬ P.Hole (P.mate x.val) :=
    fun h => h _ (P.symm (P.adj_mate (P.occupied x.property.2)))
  constructor
  · rintro ⟨s,(x | ⟨x,(_|_)⟩)⟩ ⟨t,(y | ⟨y,(_|_)⟩)⟩ e <;> simp only [read] at e
    · have h : s = t := x.property.1.symm.trans ((congrArg w e).trans y.property.1)
      subst t
      rw [show x = y from Subtype.ext e]
    · exact False.elim (P.occupied y.property.2 (e ▸ x.property.2))
    · exact False.elim (occ y (e ▸ x.property.2))
    · exact False.elim (P.occupied x.property.2 (e.symm ▸ y.property.2))
    · have h : s = t := x.property.1.symm.trans ((congrArg w e).trans y.property.1)
      subst t
      rw [show x = y from Subtype.ext e]
    · exact False.elim (P.not_both y.property.2 (e ▸ x.property.2))
    · exact False.elim (occ x (e.symm ▸ y.property.2))
    · exact False.elim (P.not_both x.property.2 (e.symm ▸ y.property.2))
    · have h : s = t := x.property.1.symm.trans
        ((congrArg w (P.mate_inj e)).trans y.property.1)
      subst t
      rw [show x = y from Subtype.ext (P.mate_inj e)]
  · intro x
    by_cases h : P.Hole x
    · exact ⟨⟨_, inl ⟨x,rfl,h⟩⟩,rfl⟩
    rcases P.one_first h with t|t
    · exact ⟨⟨_,inr (⟨x,rfl,t⟩,false)⟩,rfl⟩
    · exact ⟨⟨_,inr (⟨P.mate x,rfl,t⟩,true)⟩,P.mate_mate x⟩

def layout (P : Pairing rev w) : P.Coord ≃ S := Equiv.ofBijective P.read P.read_bijective

def align (P Q : Pairing rev w) (hr : Function.Involutive rev)
    (h : P.stock = Q.stock) : P.Coord ≃ Q.Coord :=
  Equiv.sigmaCongrRight fun s => Equiv.sumCongr
    (Fintype.equivOfCardEq (show card (P.Supply s) = card (Q.Supply s) from congrFun h s))
    (Equiv.prodCongr (Fintype.equivOfCardEq (show card (P.Root s) = card (Q.Root s)
      from P.roots_eq Q hr h s)) (Equiv.refl Bool))

/-- The transitive action used for the uniformity of typed samplers.
In particular fixed points of the symbol involution are allowed. -/
theorem conjugate (P Q : Pairing rev w) (hr : Function.Involutive rev)
    (h : P.stock = Q.stock) :
    ∃ e : Equiv.Perm S, (∀ x, w (e x) = w x) ∧ ∀ x, e (P.mate x) = Q.mate (e x) := by
  let a := P.align Q hr h
  let e := P.layout.symm.trans (a.trans Q.layout)
  have he (c : P.Coord) : e (P.read c) = Q.read (a c) := by
    change e (P.layout c) = Q.layout (a c)
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨e,?_,?_⟩
  · intro x
    obtain ⟨⟨s,c⟩,rfl⟩ := P.read_bijective.2 x
    rw [he]
    let l : P.Supply s ≃ Q.Supply s := Fintype.equivOfCardEq (congrFun h s)
    let r : P.Root s ≃ Q.Root s := Fintype.equivOfCardEq (P.roots_eq Q hr h s)
    rcases c with u | ⟨u,(_|_)⟩
    · exact (l u).property.1.trans u.property.1.symm
    · exact (r u).property.1.trans u.property.1.symm
    · have t := (r u).property.1.trans u.property.1.symm
      exact (Q.typed (Q.adj_mate (Q.occupied (r u).property.2))).trans
        ((congrArg rev t).trans (P.typed (P.adj_mate (P.occupied u.property.2))).symm)
  · intro x
    obtain ⟨⟨s,c⟩,rfl⟩ := P.read_bijective.2 x
    rw [he]
    let l : P.Supply s ≃ Q.Supply s := Fintype.equivOfCardEq (congrFun h s)
    let r : P.Root s ≃ Q.Root s := Fintype.equivOfCardEq (P.roots_eq Q hr h s)
    rcases c with u | ⟨u,(_|_)⟩
    · change e (P.mate u.val) = Q.mate (l u).val
      rw [P.mate_hole u.property.2, Q.mate_hole (l u).property.2]
      exact he ⟨s,inl u⟩
    · exact he ⟨s,inr (u,true)⟩
    · change e (P.mate (P.mate u.val)) = Q.mate (Q.mate (r u).val)
      rw [P.mate_mate, Q.mate_mate]
      exact he ⟨s,inr (u,false)⟩

theorem stock_iff (P Q : Pairing rev w) (hr : Function.Involutive rev) :
    P.stock = Q.stock ↔
      ∃ e : Equiv.Perm S, (∀ x, w (e x) = w x) ∧ ∀ x, e (P.mate x) = Q.mate (e x) := by
  refine ⟨P.conjugate Q hr,?_⟩
  rintro ⟨e,ew,em⟩
  have hh (M : Pairing rev w) (x : S) : M.Hole x ↔ M.mate x = x := by
    refine ⟨fun h => M.mate_hole h,?_⟩
    intro h y a
    exact ((M.adj_iff x y).1 a).2 (h.symm.trans (M.mate_of_adj a))
  funext s
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv e (fun x => ?_)
  simp only [ew, hh, ← em, e.injective.eq_iff]

end Response.SATGraph.Pairing

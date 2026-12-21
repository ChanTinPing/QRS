module

public import Response.SATGraph.PermutedDeck
@[expose] public section

/-!
# The two-sided physical table

A request of colour a consumes one left and one right socket of colour a.
The lists are truncated at the smaller supply. All formulas include the
case of zero supply and require no ordering of the colour alphabet.
-/

open scoped Classical
open Response.Observation
noncomputable section
namespace Response.SATGraph.Bipartite

variable {L R A : Type}

def flip (s : Bool × A) : Bool × A := (!s.1,s.2)

theorem flip_flip : Function.Involutive (flip (A := A)) := by
  rintro ⟨b,s⟩
  simp [flip]

def col (l : L → A) (r : R → A) : L ⊕ R → Bool × A :=
  Sum.elim (fun x => (false,l x)) (fun y => (true,r y))

variable [Fintype L] [Fintype R] (l : L → A) (r : R → A)

def cap (a : A) : ℕ :=
  min (Fintype.card {x // l x = a}) (Fintype.card {y // r y = a})

def slot (a : A) (i : Fin (cap l r a)) (b : Bool) : L ⊕ R :=
  match b with
  | false => Sum.inl ((Fintype.equivFin {x // l x = a}).symm
      (i.castLE (min_le_left _ _))).val
  | true => Sum.inr ((Fintype.equivFin {y // r y = a}).symm
      (i.castLE (min_le_right _ _))).val

@[simp] theorem slot_col (a : A) (i : Fin (cap l r a)) (b : Bool) :
    col l r (slot l r a i b) = (b,a) := by
  cases b
  · exact congrArg (Prod.mk false) (((Fintype.equivFin {x // l x = a}).symm
        (i.castLE (min_le_left _ _))).property)
  · exact congrArg (Prod.mk true) (((Fintype.equivFin {y // r y = a}).symm
        (i.castLE (min_le_right _ _))).property)

theorem slot_inj (a : A) (b : Bool) {i j : Fin (cap l r a)}
    (h : slot l r a i b = slot l r a j b) : i = j := by
  cases b
  · have e := (Fintype.equivFin {x // l x = a}).symm.injective
      (Subtype.ext (Sum.inl.inj h))
    have ev := congrArg Fin.val e
    exact Fin.ext ev
  · have e := (Fintype.equivFin {y // r y = a}).symm.injective
      (Subtype.ext (Sum.inr.inj h))
    have ev := congrArg Fin.val e
    exact Fin.ext ev

def deck : Deck A (L ⊕ R) where
  cap := cap l r
  slot := ⟨fun t => slot l r t.1 t.2.1 t.2.2, by
    rintro ⟨a,i,b⟩ ⟨a',j,b'⟩ h
    change slot l r a i b = slot l r a' j b' at h
    have e := congrArg (col l r) h
    simp only [slot_col, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [slot_inj l r a b h]⟩

theorem compatible : (deck l r).Compatible flip (col l r) := by
  intro a i b
  change Fin (cap l r a) at i
  change col l r (slot l r a i (!b)) = flip (col l r (slot l r a i b))
  rw [slot_col,slot_col]; rfl

theorem endpoint_col (v : Counts A) (t : (deck l r).Used v) :
    col l r ((deck l r).endpoint v t) = (t.2.2,t.1) := slot_col _ _ _ _ _

variable [Fintype A]

theorem used_card (v : Counts A) (b : Bool) (a : A) :
    Fintype.card {u : (deck l r).Used v // col l r ((deck l r).endpoint v u) = (b,a)} =
      min (cap l r a) (v a) := by
  let f : Fin (min (cap l r a) (v a)) →
      {u : (deck l r).Used v // col l r ((deck l r).endpoint v u) = (b,a)} :=
    fun i => ⟨⟨a,i,b⟩,endpoint_col l r v _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      exact Fin.ext (congrArg (fun u => u.val.2.1.val) e)
    · rintro ⟨⟨a',i,b'⟩,e⟩
      simp only [endpoint_col,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨i,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf),Fintype.card_fin]

theorem deal_stock (v : Counts A) (b : Bool) (a : A) :
    ((deck l r).deal v (compatible l r)).stock (b,a) + min (cap l r a) (v a) =
      Fintype.card {x // col l r x = (b,a)} := by
  rw [← used_card l r v b a]
  convert (deck l r).deal_census v (compatible l r) (b,a) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

omit [Fintype A] in
theorem left_card (a : A) :
    Fintype.card {x // col l r x = (false,a)} = Fintype.card {x // l x = a} := by
  let f : {x // l x = a} → {x // col l r x = (false,a)} :=
    fun x => ⟨Sum.inl x.val, congrArg (Prod.mk false) x.property⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · exact fun _ _ e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
  · rintro ⟨x|y,h⟩ <;> simp [col] at h
    exact ⟨⟨x,h⟩,rfl⟩

omit [Fintype A] in
theorem right_card (a : A) :
    Fintype.card {x // col l r x = (true,a)} = Fintype.card {y // r y = a} := by
  let f : {y // r y = a} → {x // col l r x = (true,a)} :=
    fun y => ⟨Sum.inr y.val, congrArg (Prod.mk true) y.property⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · exact fun _ _ e => Subtype.ext (Sum.inr.inj (congrArg Subtype.val e))
  · rintro ⟨x|y,h⟩ <;> simp [col] at h
    exact ⟨⟨y,h⟩,rfl⟩

/-- In the unsaturated range all requests are served, with the
inventory of each side reduced by the very same amount. Uniformity
of this particular sampler is Deck.uniform_deal with compatible and
flip_flip, even outside that range. -/
theorem deal_exact (v : Counts A) (a : A) (h : v a ≤ cap l r a) :
    ((deck l r).deal v (compatible l r)).stock (false,a) + v a =
      Fintype.card {x // l x = a} ∧
    ((deck l r).deal v (compatible l r)).stock (true,a) + v a =
      Fintype.card {y // r y = a} := by
  constructor
  · simpa only [min_eq_right h,left_card] using deal_stock l r v false a
  · simpa only [min_eq_right h,right_card] using deal_stock l r v true a

end Response.SATGraph.Bipartite

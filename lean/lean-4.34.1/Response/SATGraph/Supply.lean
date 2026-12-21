module

public import Response.SATGraph.Pairing
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
@[expose] public section

/-!
# Typed attachment counts

The finite alphabet may contain fixed points of the reversal.  All sockets
are distinguished.  The availability constraint is a condition on the old
matching and *not* on an independent copy of its words.
-/

open scoped Classical
noncomputable section
namespace Response.SATGraph.Pairing

open Fintype Sum
variable {S A J : Type*} {w : S → A} {rev : A → A} {v : J → A}

instance [Fintype S] : Fintype (Pairing rev w) :=
  Fintype.ofInjective Pairing.adj fun _ _ h => ext fun x y =>
    iff_of_eq (congrFun (congrFun h x) y)

instance [Fintype S] [Fintype J] {P : Pairing rev w} : Fintype (Attachment P v) :=
  Fintype.ofInjective Attachment.old fun _ _ h => Attachment.ext (congrFun h)

abbrev Supply (P : Pairing rev w) (s : A) := {x // w x = s ∧ P.Hole x}
abbrev Requests (rev : A → A) (v : J → A) (s : A) := {j // rev (v j) = s}

def split (P : Pairing rev w) (a : Attachment P v) (s : A) :
    Requests rev v s ↪ Supply P s where
  toFun j := ⟨a.old j, (a.label j).trans j.property, a.unused j⟩
  inj' _ _ e := Subtype.ext (a.inj (congrArg Subtype.val e))

def bundle (P : Pairing rev w) (f : ∀ s, Requests rev v s ↪ Supply P s) :
    Attachment P v where
  old j := (f _ ⟨j,rfl⟩).val
  inj := by
    intro j k h
    have same : rev (v k) = rev (v j) :=
      ((f _ ⟨k,rfl⟩).property.1).symm.trans
        ((congrArg w h.symm).trans (f _ ⟨j,rfl⟩).property.1)
    have key (s : A) (hs : rev (v k) = s) :
        (f s ⟨k,hs⟩).val = (f _ ⟨k,rfl⟩).val := by subst s; rfl
    exact congrArg Subtype.val ((f (rev (v j))).injective
      (Subtype.ext (h.trans (key _ same).symm) :
        f _ ⟨j,rfl⟩ = f _ ⟨k,same⟩))
  unused j := (f _ ⟨j,rfl⟩).property.2
  label j := (f _ ⟨j,rfl⟩).property.1

def bucketEquiv (P : Pairing rev w) (v : J → A) :
    Attachment P v ≃ (∀ s, Requests rev v s ↪ Supply P s) where
  toFun := P.split
  invFun := P.bundle
  left_inv _ := Attachment.ext fun _ => rfl
  right_inv := by
    intro f
    funext s
    apply Function.Embedding.ext
    rintro ⟨j,hj⟩
    subst s
    rfl

variable [Fintype S] [Fintype J]

def stock (P : Pairing rev w) (s : A) := card (P.Supply s)
def demand (rev : A → A) (v : J → A) (s : A) := card (Requests rev v s)

/-- The exact likelihood denominator for the joint tuple.  An oversubscribed
bucket has count zero, without any positivity assumption or truncation. -/
theorem card_attachment [Fintype A] (P : Pairing rev w) (v : J → A) :
    card (Attachment P v) = ∏ s, (P.stock s).descFactorial (demand rev v s) := by
  rw [card_congr (P.bucketEquiv v), card_pi]
  exact Finset.prod_congr rfl (fun _ _ => card_embedding_eq)

theorem has_attachment (P : Pairing rev w) (v : J → A) :
    Nonempty (Attachment P v) ↔ ∀ s, demand rev v s ≤ P.stock s := by
  constructor
  · rintro ⟨a⟩ s
    exact card_le_of_embedding (P.split a s)
  · intro h
    exact ⟨P.bundle fun s => Classical.choice
      (Function.Embedding.nonempty_of_card_le (h s))⟩

omit [Fintype S] [Fintype J] in
private theorem assigned_iff (P : Pairing rev w) (a : Attachment P v) (s : A)
    (x : P.Supply s) :
    x ∈ Set.range (P.split a s) ↔ ∃ j, a.old j = x.val := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,h⟩
    refine ⟨⟨j,(a.label j).symm.trans ((congrArg w h).trans x.property.1)⟩,?_⟩
    exact Subtype.ext h

/-- The old unused sockets missed by the injection are exactly the new holes,
including their actual names (via the map `inl`). -/
def remaining (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) (s : A) :
    {x : P.Supply s // x ∉ Set.range (P.split a s)} ≃ (P.attach a hr).Supply s :=
  Equiv.ofBijective
    (fun x => ⟨inl x.val.val, x.val.property.1,
      (P.hole_attach a hr _).2 ⟨x.val.property.2, fun j h =>
        x.property ((P.assigned_iff a s _).2 ⟨j,h⟩)⟩⟩)
    (by
      constructor
      · intro x y h
        exact Subtype.ext (Subtype.ext (inl.inj (congrArg Subtype.val h)))
      · rintro ⟨(x | j),h,hole⟩
        · obtain ⟨u,f⟩ := (P.hole_attach a hr x).1 hole
          refine ⟨⟨⟨x,h,u⟩,?_⟩,rfl⟩
          intro hx
          obtain ⟨j,hj⟩ := (P.assigned_iff a s _).1 hx
          exact f j hj
        · exact False.elim (hole (inl (a.old j)) rfl))

theorem stock_attach (P : Pairing rev w) (a : Attachment P v)
    (hr : Function.Involutive rev) (s : A) :
    demand rev v s + (P.attach a hr).stock s = P.stock s := by
  let f := P.split a s
  let e := Equiv.sumCongr (Equiv.ofInjective f f.injective) (P.remaining a hr s).symm
  have h := Fintype.card_congr (e.trans (Equiv.sumCompl (· ∈ Set.range f)))
  rw [Fintype.card_sum] at h
  exact h

/-- Fixing both words and orbit requests in a compatible matching amounts
to prescribing the exact number of holes of each symbol. -/
abbrev Pool (rev : A → A) (w : S → A) (k : A → ℕ) :=
  {P : Pairing rev w // P.stock = k}

abbrev After (rev : A → A) (w : S → A) (v : J → A) (k : A → ℕ) :=
  {Q : Pairing rev (Sum.elim w v) // Q.External ∧ Q.stock = k}

/-- Exact fixed-count version of block deletion.  The base pool has
`k s + demand rev v s` holes of symbol `s` before attachment. -/
def poolEquiv (hr : Function.Involutive rev) (w : S → A) (v : J → A) (k : A → ℕ) :
    (Σ P : Pool rev w (fun s => demand rev v s + k s), Attachment P.val v) ≃
      After rev w v k where
  toFun p := ⟨p.1.val.attach p.2 hr, p.1.val.attach_external p.2 hr, by
    funext s
    exact Nat.add_left_cancel ((p.1.val.stock_attach p.2 hr s).trans
      (congrFun p.1.property s))⟩
  invFun q := ⟨⟨q.val.cut, by
    funext s
    have t := q.val.cut.stock_attach (q.val.links q.property.1) hr s
    rw [q.val.attach_cut q.property.1 hr, q.property.2] at t
    exact t.symm⟩, q.val.links q.property.1⟩
  left_inv := by
    rintro ⟨P,a⟩
    exact congrArg (fun b : Attachment P.val v =>
      (⟨P,b⟩ : Σ R : Pool rev w (fun s => demand rev v s + k s), Attachment R.val v))
      (P.val.links_attach a hr)
  right_inv q := Subtype.ext (q.val.attach_cut q.property.1 hr)

def choices [Fintype A] (rev : A → A) (v : J → A) (k : A → ℕ) :=
  ∏ s, (demand rev v s + k s).descFactorial (demand rev v s)

theorem card_fibre [Fintype A] {k : A → ℕ}
    (P : Pool rev w (fun s => demand rev v s + k s)) :
    card (Attachment P.val v) = choices rev v k := by
  rw [card_attachment, P.property]
  rfl

theorem card_after [Fintype A] (hr : Function.Involutive rev)
    (w : S → A) (v : J → A) (k : A → ℕ) :
    card (After rev w v k) =
    card (Pool rev w (fun s => demand rev v s + k s)) * choices rev v k := by
  rw [← card_congr (poolEquiv hr w v k), card_sigma]
  simp only [card_fibre, Finset.sum_const, Finset.card_univ]
  rfl

end Response.SATGraph.Pairing

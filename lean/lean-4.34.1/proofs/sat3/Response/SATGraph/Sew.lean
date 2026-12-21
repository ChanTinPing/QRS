module

public import Response.SATGraph.Outward
@[expose] public section

/-!
# Joining old sockets in a prescribed list of pairs

Two fictitious new sockets ask for opposite symbols. After sampling
the compatible injection we suppress them, joining their old endpoints.
Doing this in two batches is exactly the same uniform experiment as
doing it once. This is a statement about the joint order and matching.
-/

open scoped Classical
open Sum Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Pairing

variable {A S J K : Type} {rev : A → A} {w : S → A}

def blank (rev : A → A) (w : S → A) : Pairing rev w where
  adj _ _ := False
  symm h := h.elim
  loopless _ h := h
  unique h := h.elim
  typed h := h.elim

def asks (rev : A → A) (a : J → A) (z : J × Bool) : A :=
  if z.2 then a z.1 else rev (a z.1)

abbrev Order (P : Pairing rev w) (a : J → A) := Attachment P (asks rev a)

variable (P : Pairing rev w) {a : J → A} (d : P.Order a) (hr : Function.Involutive rev)

include hr in
theorem across (j : J) (b : Bool) :
    w (d.old (j,!b)) = rev (w (d.old (j,b))) := by
  rw [d.label,d.label]
  cases b <;> simp [asks,hr _]

include hr in
theorem oriented (j : J) : w (d.old (j,false)) = a j := by simpa [asks,hr _] using d.label (j,false)

def sew : Pairing rev w where
  adj x y := P.adj x y ∨ ∃ j b, d.old (j,b) = x ∧ d.old (j,!b) = y
  symm := by
    rintro _ _ (h | ⟨j,b,rfl,rfl⟩)
    · exact Or.inl (P.symm h)
    · exact Or.inr ⟨j,!b,rfl,by simp⟩
  loopless := by
    rintro x (h|⟨j,b,h₁,h₂⟩)
    · exact P.loopless x h
    · have he := d.inj (h₁.trans h₂.symm)
      cases b <;> simp at he
  unique := by
    rintro x y z (h|⟨i,b,hx,rfl⟩) (k|⟨j,c,hx',rfl⟩)
    · exact P.unique h k
    · exact False.elim (d.unused (j,c) _ (hx'.symm ▸ h))
    · exact False.elim (d.unused (i,b) _ (hx.symm ▸ k))
    · cases d.inj (hx.trans hx'.symm)
      rfl
  typed := by
    rintro x y (h|⟨j,b,rfl,rfl⟩)
    · exact P.typed h
    · exact P.across d hr j b

theorem sew_hole (x : S) :
    (P.sew d hr).Hole x ↔ P.Hole x ∧ ∀ z, d.old z ≠ x := by
  constructor
  · intro hx
    refine ⟨fun y hy => hx y (Or.inl hy),?_⟩
    rintro ⟨j,b⟩ h
    exact hx _ (Or.inr ⟨j,b,h,rfl⟩)
  · rintro ⟨hx,h⟩ y (e|⟨j,b,ex,_⟩)
    · exact hx y e
    · exact h _ ex

def stockEquiv (s : A) : (P.sew d hr).Supply s ≃ (P.attach d hr).Supply s := by
  let F : (P.sew d hr).Supply s → (P.attach d hr).Supply s := fun x =>
    ⟨inl x.val,x.property.1,(P.hole_attach d hr _).mpr ((P.sew_hole d hr _).mp x.property.2)⟩
  refine Equiv.ofBijective F ⟨fun _ _ e => Subtype.ext (inl.inj (congrArg Subtype.val e)),?_⟩
  rintro ⟨x|z,h,hx⟩
  · exact ⟨⟨x,h,(P.sew_hole d hr _).mpr ((P.hole_attach d hr _).mp hx)⟩,rfl⟩
  · exact False.elim (hx (inl (d.old z)) rfl)

include hr in
theorem sew_stock [Fintype S] [Fintype J] (s : A) :
    demand rev (asks rev a) s + (P.sew d hr).stock s = P.stock s := by
  have e : (P.sew d hr).stock s = (P.attach d hr).stock s := card_congr (P.stockEquiv d hr s)
  rw [e,P.stock_attach]

variable {b : K → A}

def combine (u : (P.sew d hr).Order b) : P.Order (Sum.elim a b) where
  old z := Sum.elim (fun j => d.old (j,z.2)) (fun k => u.old (k,z.2)) z.1
  inj := by
    rintro ⟨j|k,l⟩ ⟨j'|k',l'⟩ e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · cases d.inj e; rfl
    · exact False.elim (((P.sew_hole d hr _).mp (u.unused _)).2 _ e)
    · exact False.elim (((P.sew_hole d hr _).mp (u.unused _)).2 _ e.symm)
    · cases u.inj e; rfl
  unused := by
    rintro ⟨j|k,l⟩
    · exact d.unused _
    · exact ((P.sew_hole d hr _).mp (u.unused _)).1
  label := by
    rintro ⟨j|k,l⟩
    · exact d.label _
    · exact u.label _

def start (d' : P.Order (Sum.elim a b)) : P.Order a where
  old z := d'.old (inl z.1,z.2)
  inj := by rintro ⟨j,l⟩ ⟨j',l'⟩ e; cases d'.inj e; rfl
  unused _ := d'.unused _
  label _ := d'.label _

def finish (d' : P.Order (Sum.elim a b)) : (P.sew (P.start d') hr).Order b where
  old z := d'.old (inr z.1,z.2)
  inj := by rintro ⟨k,l⟩ ⟨k',l'⟩ e; cases d'.inj e; rfl
  unused z := by
    rw [sew_hole]
    refine ⟨d'.unused _,fun j h => ?_⟩
    cases d'.inj h
  label _ := d'.label _

def batches (a : J → A) (b : K → A) :
    (Σ d : P.Order a, (P.sew d hr).Order b) ≃ P.Order (Sum.elim a b) where
  toFun x := P.combine x.1 hr x.2
  invFun u := ⟨P.start u,P.finish hr u⟩
  left_inv x := rfl
  right_inv u := by apply Attachment.ext; rintro ⟨j|k,l⟩ <;> rfl

theorem sew_combine (u : (P.sew d hr).Order b) :
    P.sew (P.combine d hr u) hr = (P.sew d hr).sew u hr := by
  apply Pairing.ext
  intro x y
  constructor
  · rintro (h|⟨j|k,l,h₁,h₂⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨j,l,h₁,h₂⟩)
    · exact Or.inr ⟨k,l,h₁,h₂⟩
  · rintro ((h|⟨j,l,h₁,h₂⟩)|⟨k,l,h₁,h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨inl j,l,h₁,h₂⟩
    · exact Or.inr ⟨inr k,l,h₁,h₂⟩

variable [Fintype A] [Fintype S] [Fintype J] [Fintype K]

omit [Fintype A] in
theorem same_inventory (d' : P.Order a) :
    (P.sew d hr).stock = (P.sew d' hr).stock := by
  funext s
  exact Nat.add_left_cancel ((P.sew_stock d hr s).trans (P.sew_stock d' hr s).symm)

theorem uniform_batches (a : J → A) (b : K → A)
    [Nonempty (P.Order a)] [∀ d : P.Order a, Nonempty ((P.sew d hr).Order b)]
    [Nonempty (P.Order (Sum.elim a b))]
    (f : P.Order (Sum.elim a b) → ℝ) :
    avg (uniform (P.Order (Sum.elim a b))) f =
      avg (uniform (P.Order a)) (fun c => avg (uniform ((P.sew c hr).Order b))
        (fun u => f (P.combine c hr u))) := by
  let x := Classical.choice ‹Nonempty (P.Order a)›
  apply uniform_sigma (P.batches hr a b)
    (c := Fintype.card ((P.sew x hr).Order b))
  intro y
  simp only [Order,card_attachment,P.same_inventory y hr x]

end Response.SATGraph.Pairing

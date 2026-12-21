module

public import Response.ERLower.PairingOrbit
@[expose] public section

open scoped Classical
open Equiv Fintype
noncomputable section
namespace Response.ERLower.PairingOrbit
open Response.SATGraph

variable {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}

abbrev Flip (rev : A → A) (s : A) := {b : Bool // b = true → rev s = s}

abbrev Moves (P : Pairing rev w) :=
  ∀ s, Perm (P.Supply s) × Perm (P.Root s) × (P.Root s → Flip rev s)

def twist (b x : Bool) : Bool := if b then !x else x
@[simp] theorem twist_twice (b x : Bool) : twist b (twist b x) = x := by cases b <;> cases x <;> rfl
@[simp] theorem twist_false (b : Bool) : twist b false = b := by cases b <;> rfl
@[simp] theorem twist_not (b x : Bool) : twist b (!x) = !(twist b x) := by cases b <;> cases x <;> rfl

def permBits {X : Type*} (e : Perm X) (ε : X → Bool) : Perm (X × Bool) where
  toFun a := (e a.1,twist (ε a.1) a.2)
  invFun a := (e.symm a.1,twist (ε (e.symm a.1)) a.2)
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

def arrange (P : Pairing rev w) (f : Moves P) : Perm P.Coord :=
  Equiv.sigmaCongrRight fun s => Equiv.sumCongr (f s).1 (permBits (f s).2.1 (fun x => ((f s).2.2 x).val))

def physical (P : Pairing rev w) (f : Moves P) : Perm S :=
  P.layout.symm.trans ((arrange P f).trans P.layout)

theorem physical_read (P : Pairing rev w) (f : Moves P) (c : P.Coord) :
    physical P f (P.read c) = P.read (arrange P f c) := by
  change physical P f (P.layout c) = P.layout (arrange P f c)
  simp only [physical,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem sym_label (P : Pairing rev w) {s : A} (r : P.Root s) :
    w (P.mate r.val) = rev s :=
  (P.typed (P.adj_mate (P.occupied r.property.2))).trans (congrArg rev r.property.1)

theorem read_label (P : Pairing rev w) {s : A} (r : P.Root s) (b : Bool) :
    w (P.read ⟨s,Sum.inr (r,b)⟩) = (if b then rev s else s) := by
  cases b
  · exact r.property.1
  · exact sym_label P r

theorem physical_label (P : Pairing rev w) (f : Moves P) (x : S) :
    w (physical P f x) = w x := by
  obtain ⟨⟨s,c⟩,rfl⟩ := P.read_bijective.surjective x
  rw [physical_read]
  rcases c with u|⟨r,b⟩
  · exact ((f s).1 u).property.1.trans u.property.1.symm
  · change w (P.read ⟨s,Sum.inr ((f s).2.1 r, twist ((f s).2.2 r).val b)⟩) =
        w (P.read ⟨s,Sum.inr (r,b)⟩)
    rw [read_label P ((f s).2.1 r) (twist ((f s).2.2 r).val b),read_label P r b]
    obtain ⟨t,ht⟩ := (f s).2.2 r
    cases t <;> cases b <;> simp_all [twist]

def switch (P : Pairing rev w) : P.Coord → P.Coord
  | ⟨s,Sum.inl u⟩ => ⟨s,Sum.inl u⟩
  | ⟨s,Sum.inr (r,b)⟩ => ⟨s,Sum.inr (r,!b)⟩

theorem read_switch (P : Pairing rev w) (c : P.Coord) :
    P.read (switch P c) = P.mate (P.read c) := by
  obtain ⟨s,u|⟨r,b⟩⟩ := c
  · exact (P.mate_hole u.property.2).symm
  · cases b
    · rfl
    · exact (P.mate_mate r.val).symm

theorem arrange_switch (P : Pairing rev w) (f : Moves P) (c : P.Coord) :
    arrange P f (switch P c) = switch P (arrange P f c) := by
  obtain ⟨s,u|⟨r,b⟩⟩ := c
  · rfl
  · simp [arrange,switch,permBits]

def fromMoves (P : Pairing rev w) (f : Moves P) : Into P P :=
  ⟨⟨physical P f,physical_label P f⟩,fun x => by
    obtain ⟨c,rfl⟩ := P.read_bijective.surjective x
    rw [← read_switch P c,physical_read,physical_read,arrange_switch,read_switch]⟩

theorem fromMoves_inj (P : Pairing rev w) : Function.Injective (fromMoves P) := by
  intro f g h
  have hh : ∀ c, arrange P f c = arrange P g c := by
    intro c
    apply P.read_bijective.injective
    rw [← physical_read,← physical_read]
    exact congrArg (fun z : Into P P => z.val.val (P.read c)) h
  funext s
  apply Prod.ext
  · apply Equiv.ext
    intro x
    have t := hh ⟨s,Sum.inl x⟩
    exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp t).2)
  · apply Prod.ext
    · apply Equiv.ext
      intro x
      have t := hh ⟨s,Sum.inr (x,false)⟩
      exact congrArg Prod.fst (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp t).2))
    · funext x
      apply Subtype.ext
      have t := hh ⟨s,Sum.inr (x,false)⟩
      simpa [arrange,permBits] using congrArg Prod.snd (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp t).2))

omit [Fintype S] [Fintype A] in
theorem hole_iff_mate (P : Pairing rev w) (x : S) : P.Hole x ↔ P.mate x = x := by
  refine ⟨P.mate_hole,?_⟩
  intro h y a
  exact ((P.adj_iff x y).1 a).2 (h.symm.trans (P.mate_of_adj a))

omit [Fintype S] [Fintype A] in
theorem auto_hole (P : Pairing rev w) (g : Into P P) (x : S) :
    P.Hole (g.val.val x) ↔ P.Hole x := by
  rw [hole_iff_mate,hole_iff_mate,← g.property,g.val.val.injective.eq_iff]

def holeAction (P : Pairing rev w) (g : Into P P) (s : A) : Perm (P.Supply s) :=
  Equiv.subtypeEquiv g.val.val (by intro x; rw [g.val.property x,auto_hole])

theorem root_flip_fixed (P : Pairing rev w) (g : Into P P) {s : A} (r : P.Root s)
    (h : ¬ P.First (g.val.val r.val)) : rev s = s := by
  have hx := r.property.2
  rcases hx with hx|⟨hx,_⟩
  · exfalso
    apply h
    left
    rw [← g.property,g.val.property,g.val.property]
    exact hx
  · exact (sym_label P r).symm.trans (hx.symm.trans r.property.1)

def rootFlip (P : Pairing rev w) (g : Into P P) {s : A} (r : P.Root s) : Flip rev s :=
  ⟨if P.First (g.val.val r.val) then false else true,by
    intro h
    by_cases hf : P.First (g.val.val r.val)
    · simp [hf] at h
    · exact root_flip_fixed P g r hf⟩

def rootImage (P : Pairing rev w) (g : Into P P) {s : A} (r : P.Root s) : P.Root s := by
  let y := g.val.val r.val
  have hw : w y = s := (g.val.property _).trans r.property.1
  by_cases h : P.First y
  · exact ⟨y,hw,h⟩
  have ho : ¬ P.Hole y := fun he => P.occupied r.property.2 ((auto_hole P g _).1 he)
  have hs : rev s = s := root_flip_fixed P g r h
  exact ⟨P.mate y, (P.typed (P.adj_mate ho)).trans ((congrArg rev hw).trans hs),
    (P.one_first ho).resolve_left h⟩

theorem root_read (P : Pairing rev w) (g : Into P P) {s : A} (r : P.Root s) (b : Bool) :
    g.val.val (P.read ⟨s,Sum.inr (r,b)⟩) =
      P.read ⟨s,Sum.inr (rootImage P g r, twist (rootFlip P g r).val b)⟩ := by
  by_cases h : P.First (g.val.val r.val)
  · cases b
    · simp [rootFlip,rootImage,h,Pairing.read,twist]
    · simpa [rootFlip,rootImage,h,Pairing.read,twist] using g.property r.val
  · cases b
    · simp [rootFlip,rootImage,h,Pairing.read,twist, P.mate_mate]
    · simpa [rootFlip,rootImage,h,Pairing.read,twist] using g.property r.val

theorem root_image_inj (P : Pairing rev w) (g : Into P P) (s : A) :
    Function.Injective (rootImage P g (s:=s)) := by
  intro r q e
  have r₀ := root_read P g r (rootFlip P g r).val
  have q₀ := root_read P g q (rootFlip P g q).val
  have tf (b : Bool) : twist b b = false := by cases b <;> rfl
  rw [tf] at r₀ q₀
  rw [e] at r₀
  have z := P.read_bijective.injective (g.val.val.injective (r₀.trans q₀.symm))
  exact congrArg Prod.fst (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp z).2))

def rootAction (P : Pairing rev w) (g : Into P P) (s : A) : Perm (P.Root s) :=
  Equiv.ofBijective (rootImage P g) ⟨root_image_inj P g s,
    Finite.surjective_of_injective (root_image_inj P g s)⟩

theorem fromMoves_surj (P : Pairing rev w) : Function.Surjective (fromMoves P) := by
  intro g
  let f : Moves P := fun s => (holeAction P g s,rootAction P g s,rootFlip P g)
  refine ⟨f,Subtype.ext (Subtype.ext (Equiv.ext (fun x => ?_)))⟩
  obtain ⟨⟨s,u|⟨r,b⟩⟩,rfl⟩ := P.read_bijective.surjective x
  · change physical P f (P.read ⟨s,Sum.inl u⟩) = g.val.val u.val
    rw [physical_read]
    rfl
  · change physical P f (P.read ⟨s,Sum.inr (r,b)⟩) = g.val.val (P.read ⟨s,Sum.inr (r,b)⟩)
    rw [physical_read]
    exact (root_read P g r b).symm

omit [Fintype A] in
theorem card_flip (s : A) : card (Flip rev s) = if rev s = s then 2 else 1 := by
  by_cases h : rev s = s
  · rw [ite_eq_left h]
    exact (card_congr (Equiv.ofBijective (fun b : Flip rev s => b.val)
      ⟨Subtype.val_injective,fun b => ⟨⟨b,fun _ => h⟩,rfl⟩⟩)).trans card_bool
  · rw [ite_eq_right h]
    apply card_eq_one_iff.mpr
    refine ⟨⟨false,by simp⟩,?_⟩
    rintro ⟨b,hb⟩
    cases b
    · rfl
    · exact False.elim (h (hb rfl))

theorem card_auto (P : Pairing rev w) :
    card (Into P P) = ∏ s, (P.stock s).factorial *
      (P.roots s).factorial * (if rev s = s then 2 else 1)^(P.roots s) := by
  rw [← card_congr (Equiv.ofBijective (fromMoves P) ⟨fromMoves_inj P,fromMoves_surj P⟩)]
  rw [card_pi]
  apply Finset.prod_congr rfl
  intro s _
  rw [card_prod,card_prod,card_perm,card_perm,Fintype.card_fun,card_flip]
  exact (Nat.mul_assoc _ _ _).symm

/-- Divisor-free exact number of compatible partial matchings. The
conditional experiment fixes the physical word and its requested
unmatched stock. A witness is necessary only to certify feasibility. -/
theorem card_compatible (hr : Function.Involutive rev) (P : Pairing rev w) :
    card (Pairing.Pool rev w P.stock) *
      (∏ s, (P.stock s).factorial * (P.roots s).factorial *
        (if rev s = s then 2 else 1)^(P.roots s)) =
      ∏ s, (card (Fibre w s)).factorial := by
  rw [← card_auto]
  exact orbit_mul_stabilizer hr P

end Response.ERLower.PairingOrbit

#print axioms Response.ERLower.PairingOrbit.card_compatible

module

public import Response.QRS.FourCornersRetract
@[expose] public section

/-!
# Why restricting actual gates to a minimum word image gives two kinds of tables

The only input here is deterministic: unary word composition, a word retract
of least nonconstant rank, and closure under opening one slot of a binary
table. No invariant pair weights or critical probabilistic limit is assumed.
-/

namespace Response.QRS.Corner

variable {I A : Type*} {E : I → Type*} {G : ∀ i j, (E j → E i) → Prop}
  {b : I} {e : A → E b} {h : E b → A} {F : Gates E}

def Const {X Y : Type*} (g : X → Y) : Prop := ∀ x y, g x = g y

/-- A witness that the retract attains the least nonconstant image rank. -/
def MinRank (G : ∀ i j, (E j → E i) → Prop) (A : Type*) : Prop :=
  ∀ i j (w : E j → E i), Word G i j w → ¬ Const w →
    Nat.card A ≤ Nat.card (Set.range w)

/-- Binary tables were formed by freezing actual gate slots, so each
one-input section is among the allowed one-slot maps. -/
def HasSections (G : ∀ i j, (E j → E i) → Prop) (F : Gates E) : Prop :=
  ∀ i j k T, F i j k T → (∀ x, G i k (T x)) ∧ (∀ y, G i j (fun x => T x y))

theorem compressed_word [Finite A] (he : Function.LeftInverse h e)
    (hr : Word G b b (e ∘ h)) (hm : MinRank G A) {g : E b → E b}
    (hg : Word G b b g) :
    Const (h ∘ g ∘ e) ∨ Function.Bijective (h ∘ g ∘ e) := by
  by_cases hc : Const (h ∘ g ∘ e)
  · exact Or.inl hc
  let w := e ∘ h ∘ g ∘ e ∘ h
  have hw : Word G b b w := hr.join (hg.join hr)
  have aid (x : A) : h (w (e x)) = h (g (e x)) := by
    change h (e (h (g (e (h (e x)))))) = _
    rw [he,he]
  have wn : ¬ Const w := by
    intro hh
    apply hc
    intro x y
    exact (aid x).symm.trans ((congrArg h (hh (e x) (e y))).trans (aid y))
  let f : Set.range w → A := fun x => h x.val
  have fi : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ hh
    apply Subtype.ext
    change h (w x) = h (w y) at hh
    change e (h (g (e (h x)))) = e (h (g (e (h y))))
    change h (e (h (g (e (h x))))) = h (e (h (g (e (h y))))) at hh
    rw [he,he] at hh
    exact congrArg e hh
  let : Finite (Set.range w) := Finite.of_injective f fi
  let : Fintype (Set.range w) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  have hcard := hm _ _ _ hw wn
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hcard
  obtain ⟨j⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
  have fj : Function.Surjective (f ∘ j) := Finite.surjective_of_injective (fi.comp j.injective)
  have sur : Function.Surjective (h ∘ g ∘ e) := by
    intro a
    obtain ⟨c,hc'⟩ := fj a
    obtain ⟨x,hx⟩ := (j c).property
    refine ⟨h x,?_⟩
    change h (g (e (h x))) = a
    change h (j c).val = a at hc'
    rw [←hc', ←hx]
    exact (he _).symm
  exact Or.inr ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

theorem compressed_rows_cols [Finite A] (he : Function.LeftInverse h e)
    (hw : Word G b b (e ∘ h)) (hm : MinRank G A) (hs : HasSections G F)
    {L : A → A → A} (hL : projected G F e h L) :
    (∀ x, Const (L x) ∨ Function.Bijective (L x)) ∧
    (∀ y, Const (fun x => L x y) ∨ Function.Bijective (fun x => L x y)) := by
  obtain ⟨i,j,k,T,hT,w,u,v,hw',hu,hv,rfl⟩ := hL
  refine ⟨fun x => ?_,fun y => ?_⟩
  · let r := T (u (e x))
    have hr : G i k r := (hs i j k T hT).1 _
    exact compressed_word he hw hm (hw'.join (Word.cons hr hv))
  · let c := fun a => T a (v (e y))
    have hc : G i j c := (hs i j k T hT).2 _
    exact compressed_word he hw hm (hw'.join (Word.cons hc hu))

def RowCol (L : A → A → A) : Prop :=
  (∀ x, Const (L x) ∨ Function.Bijective (L x)) ∧
  (∀ y, Const (fun x => L x y) ∨ Function.Bijective (fun x => L x y))

def Both (L : A → A → A) : Prop :=
  (∃ x x' y, L x y ≠ L x' y) ∧ (∃ x y y', L x y ≠ L x y')

def Absorbing (L : A → A → A) : Prop :=
  ∃ i j, Const (L i) ∧ Const (fun x => L x j) ∧
    (∀ x, x ≠ i → Function.Bijective (L x)) ∧
    (∀ y, y ≠ j → Function.Bijective (fun x => L x y))

private theorem constRow_gives_col {L : A → A → A}
    (hh : RowCol L) (hb : ∃ x y y', L x y ≠ L x y')
    {i : A} (hi : Const (L i)) : ∃ j, Const (fun x => L x j) := by
  obtain ⟨x,y,y',hne⟩ := hb
  have hx : x ≠ i := by
    intro he
    exact hne (he ▸ hi y y')
  have hrow := (hh.1 x).resolve_left (fun e => hne (e y y'))
  obtain ⟨j,hj⟩ := hrow.2 (L i y)
  refine ⟨j,(hh.2 j).resolve_right ?_⟩
  intro hj'
  exact hx (hj'.1 (hj.trans (hi y j)))

theorem compressed_classification {L : A → A → A} (hh : RowCol L)
    (hb : Both L) : Latin L ∨ Absorbing L := by
  classical
  by_cases hcr : ∃ i, Const (L i)
  · obtain ⟨i,hi⟩ := hcr
    obtain ⟨j,hj⟩ := constRow_gives_col hh hb.2 hi
    obtain ⟨x,x',k,hk⟩ := hb.1
    have hk' := (hh.2 k).resolve_left (fun hk' => hk (hk' x x'))
    obtain ⟨a,l,l',ha⟩ := hb.2
    have ha' := (hh.1 a).resolve_left (fun ha' => ha (ha' l l'))
    refine Or.inr ⟨i,j,hi,hj,fun z hz => (hh.1 z).resolve_left ?_,
      fun w hw => (hh.2 w).resolve_left ?_⟩
    · intro hr
      exact hz (hk'.1 ((hr k j).trans ((hj z i).trans (hi j k))))
    · intro hc
      exact hw (ha'.1 ((hc a i).trans ((hi w j).trans (hj i a))))
  · left
    refine ⟨fun x => (hh.1 x).resolve_left (fun h => hcr ⟨x,h⟩),
      fun y => (hh.2 y).resolve_left ?_⟩
    intro hc
    obtain ⟨x,hx⟩ := constRow_gives_col (L := fun x y => L y x) ⟨hh.2,hh.1⟩
      (by obtain ⟨a,b,c,h⟩ := hb.1; exact ⟨c,a,b,h⟩) hc
    exact hcr ⟨x,hx⟩

theorem actual_compressed_classification [Finite A] (he : Function.LeftInverse h e)
    (hw : Word G b b (e ∘ h)) (hm : MinRank G A) (hs : HasSections G F)
    {L : A → A → A} (hL : projected G F e h L) (hb : Both L) :
    Latin L ∨ Absorbing L :=
  compressed_classification (compressed_rows_cols he hw hm hs hL) hb

end Response.QRS.Corner

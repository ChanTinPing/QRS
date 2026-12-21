module

public import Response.ERLower.BlankRepair
public import Response.SATGraph.OrderedPool
@[expose] public section

/-! A saturated one-pool deck, in both the paired-colour and
self-reversing buckets. Outside the feasible inventory it truncates
each request class, rather than discontinuously replacing the graph. -/
open scoped Classical
open Finset Fintype Equiv Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {A C S : Type} [Fintype S] {rev : A → A} (tag : S → A) (rep : C → A)

def endLabel (a : C) (b : Bool) : A :=
  if b then rev (rep a) else rep a

abbrev supply (s : A) : ℕ := card {x // tag x=s}

def singleCap (a : C) : ℕ :=
  if rep a=rev (rep a) then supply tag (rep a)/2
  else min (supply tag (rep a)) (supply tag (rev (rep a)))

def Rank (a : C) (i : Fin (singleCap (rev:=rev) tag rep a)) (b : Bool) :
    Fin (supply tag (endLabel (rev:=rev) rep a b)) := by
  by_cases h : rep a=rev (rep a)
  · refine ⟨2*i.val+(if b then 1 else 0),?_⟩
    have hi := i.isLt
    simp only [singleCap,ite_eq_left h] at hi
    cases b <;> simp [endLabel,← h] <;> omega
  · refine ⟨i.val,?_⟩
    have hi := i.isLt
    simp only [singleCap,ite_eq_right h] at hi
    cases b
    · exact (lt_min_iff.mp hi).1
    · exact (lt_min_iff.mp hi).2

theorem Rank_val (a : C) (i : Fin (singleCap (rev:=rev) tag rep a)) (b : Bool) :
    (Rank tag rep a i b).val =
      if rep a=rev (rep a) then 2*i.val+(if b then 1 else 0) else i.val := by
  unfold Rank
  split <;> simp_all

def singleSlot (a : C) (i : Fin (singleCap (rev:=rev) tag rep a)) (b : Bool) : S :=
  ((Fintype.equivFin {x // tag x=endLabel (rev:=rev) rep a b}).symm (Rank tag rep a i b)).val

theorem singleSlot_tag (a : C) (i : Fin (singleCap (rev:=rev) tag rep a)) (b : Bool) :
    tag (singleSlot tag rep a i b)=endLabel (rev:=rev) rep a b :=
  ((Fintype.equivFin {x // tag x=endLabel (rev:=rev) rep a b}).symm (Rank tag rep a i b)).property

def Separated : Prop :=
  ∀ a a' b b', endLabel (rev:=rev) rep a b=endLabel (rev:=rev) rep a' b' → a=a'

def fiberIndex (x : S) : ℕ :=
  (Fintype.equivFin {y // tag y=tag x} ⟨x,rfl⟩).val

theorem fiberIndex_as (x : S) (s : A) (h : tag x=s) :
    fiberIndex tag x=(Fintype.equivFin {y // tag y=s} ⟨x,h⟩).val := by subst s; rfl

theorem fiberIndex_slot (a : C) (i : Fin (singleCap (rev:=rev) tag rep a)) (b : Bool) :
    fiberIndex tag (singleSlot tag rep a i b)=(Rank tag rep a i b).val := by
  rw [fiberIndex_as tag _ _ (singleSlot_tag tag rep a i b)]
  change ((Fintype.equivFin {x : S // tag x=endLabel (rev:=rev) rep a b})
    ((Fintype.equivFin {x : S // tag x=endLabel (rev:=rev) rep a b}).symm (Rank tag rep a i b))).val = _
  exact congrArg Fin.val ((Fintype.equivFin {x : S // tag x=endLabel (rev:=rev) rep a b}).apply_symm_apply
    (Rank tag rep a i b))

theorem same_class_slot (a : C) (i j : Fin (singleCap (rev:=rev) tag rep a)) (b b' : Bool)
    (h : singleSlot tag rep a i b=singleSlot tag rep a j b') :
    i=j ∧ b=b' := by
  have hh := congrArg tag h
  simp only [singleSlot_tag] at hh
  have hv := congrArg (fiberIndex tag) h
  simp only [fiberIndex_slot] at hv
  by_cases hr : rep a=rev (rep a)
  · simp only [Rank_val,ite_eq_left hr] at hv
    constructor
    · apply Fin.ext; cases b <;> cases b' <;> simp at hv <;> omega
    · cases b <;> cases b' <;> simp at hv ⊢ <;> omega
  · have hb : b=b' := by
      cases b <;> cases b' <;> simp_all [endLabel,eq_comm]
    exact ⟨Fin.ext (by simpa only [Rank_val,ite_eq_right hr] using hv),hb⟩

abbrev singleDeck (sep : Separated (rev:=rev) rep) : Deck C S where
  cap := singleCap (rev:=rev) tag rep
  slot := ⟨fun t => singleSlot tag rep t.1 t.2.1 t.2.2, by
    rintro ⟨a,i,b⟩ ⟨a',j,b'⟩ h
    change singleSlot tag rep a i b=singleSlot tag rep a' j b' at h
    have ha := sep a a' b b' ((singleSlot_tag _ _ _ _ _).symm.trans
      ((congrArg tag h).trans (singleSlot_tag _ _ _ _ _)))
    subst a'
    obtain ⟨rfl,rfl⟩ := same_class_slot tag rep a i j b b' h
    rfl⟩

theorem singleDeck_compatible (hr : Function.Involutive rev) (sep : Separated (rev:=rev) rep) :
    (singleDeck tag rep sep).Compatible rev tag := by
  intro a i b
  change Fin (singleCap (rev:=rev) tag rep a) at i
  change tag (singleSlot tag rep a i (!b))=rev (tag (singleSlot tag rep a i b))
  simp only [singleSlot_tag]
  cases b
  · rfl
  · exact (hr (rep a)).symm


variable [Fintype A] {J : Type} [Fintype J]

def singleCounts (r : J → C) (a : C) : ℕ := card {j // r j=a}

def rankRequest (r : J → C) (j : J) : Fin (singleCounts r (r j)) :=
  Fintype.equivFin {i // r i=r j} ⟨j,rfl⟩

theorem rankRequest_at (r : J → C) (a : C) (j : {u // r u=a}) :
    (rankRequest r j.val).val=(Fintype.equivFin {u // r u=a} j).val := by
  obtain ⟨j,hj⟩ := j
  subst a
  rfl

def onDeckOrders (hr : Function.Involutive rev) (sep : Separated (rev:=rev) rep)
    (r : J → C) (fit : ∀ a, singleCounts r a≤singleCap (rev:=rev) tag rep a) :
    BlankOrder rev tag (rep ∘ r) where
  old j := (singleDeck tag rep sep).atRank (r j.1) ((rankRequest r j.1).castLE (fit _)) j.2
  inj := by
    rintro ⟨j,b⟩ ⟨k,c⟩ h
    have h0 := (singleDeck tag rep sep).slot.injective h
    have aeq : r j=r k := congrArg Sigma.fst h0
    have hbits : b=c := congrArg (fun t : Σ a, Fin (singleCap (rev:=rev) tag rep a) × Bool => t.2.2) h0
    have hv : (rankRequest r j).val=(rankRequest r k).val :=
      congrArg (fun t : Σ a, Fin (singleCap (rev:=rev) tag rep a) × Bool => t.2.1.val) h0
    have hk := rankRequest_at r (r j) ⟨k,aeq.symm⟩
    have he : j=k := congrArg Subtype.val ((Fintype.equivFin {i // r i=r j}).injective (Fin.ext (hv.trans hk)))
    exact Prod.ext he hbits
  unused _ _ h := h
  label := by
    rintro ⟨j,b⟩
    change tag (singleSlot tag rep (r j) _ b)=rev (asks rev (rep ∘ r) (j,b))
    refine (singleSlot_tag tag rep (r j) _ b).trans ?_
    cases b
    · exact (hr (rep (r j))).symm
    · rfl

omit [Fintype A] in
theorem deal_orders (hr : Function.Involutive rev) (sep : Separated (rev:=rev) rep)
    (r : J → C) (fit : ∀ a, singleCounts r a≤singleCap (rev:=rev) tag rep a) :
    sewBlank hr (onDeckOrders tag rep hr sep r fit)=
      (singleDeck tag rep sep).deal (singleCounts r) (singleDeck_compatible tag rep hr sep) := by
  apply Pairing.ext
  intro x y
  change (False ∨ ∃ j b,
    (singleDeck tag rep sep).atRank (r j) ((rankRequest r j).castLE (fit _)) b=x ∧
    (singleDeck tag rep sep).atRank (r j) ((rankRequest r j).castLE (fit _)) (!b)=y) ↔
    (singleDeck tag rep sep).paired (singleCounts r) x y
  simp only [false_or,Deck.paired]
  constructor
  · rintro ⟨j,b,hx,hy⟩
    exact ⟨r j,_,b,(rankRequest r j).isLt,hx,hy⟩
  · rintro ⟨a,i,b,hi,hx,hy⟩
    let j : {u // r u=a} := (Fintype.equivFin {u // r u=a}).symm ⟨i.val,hi⟩
    have hv : (rankRequest r j.val).val=i.val :=
      (rankRequest_at r a j).trans (congrArg Fin.val
        ((Fintype.equivFin {u // r u=a}).apply_symm_apply (⟨i.val,hi⟩ : Fin (singleCounts r a))))
    have hall (u : J) (a : C) (hh : r u=a) (i : Fin (singleCap (rev:=rev) tag rep a))
        (hv : (rankRequest r u).val=i.val) (b : Bool) :
        (singleDeck tag rep sep).atRank (r u) ((rankRequest r u).castLE (fit _)) b =
          (singleDeck tag rep sep).atRank a i b := by
      subst a
      exact congrArg (fun t => singleSlot tag rep (r u) t b) (Fin.ext hv)
    exact ⟨j.val,b,(hall _ _ j.property i hv b).trans hx,
      (hall _ _ j.property i hv (!b)).trans hy⟩

theorem single_uniform_requests (hr : Function.Involutive rev)
    (sep : Separated (rev:=rev) rep) (r : J → C)
    (fit : ∀ a, singleCounts r a≤singleCap (rev:=rev) tag rep a)
    (f : Pairing rev tag → ℝ) :
    letI : Nonempty (BlankOrder rev tag (rep ∘ r)) := ⟨onDeckOrders tag rep hr sep r fit⟩
    avg (uniform (BlankOrder rev tag (rep ∘ r))) (fun d => f (sewBlank hr d)) =
      deckValue (singleDeck tag rep sep) (singleCounts r) (singleDeck_compatible tag rep hr sep) f := by
  letI : Nonempty (BlankOrder rev tag (rep ∘ r)) := ⟨onDeckOrders tag rep hr sep r fit⟩
  apply order_deck _ _ _ hr ?_ f
  intro d
  exact ((Pairing.blank rev tag).same_inventory d hr (onDeckOrders tag rep hr sep r fit)).trans
    (congrArg Pairing.stock (deal_orders tag rep hr sep r fit))

end Response.ERLower

#print axioms Response.ERLower.single_uniform_requests

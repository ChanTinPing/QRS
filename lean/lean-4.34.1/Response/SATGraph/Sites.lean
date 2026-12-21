module

public import Response.SATGraph.Roles
@[expose] public section

/-!
# Physical coordinates on equal-slot two-sided blocks

One index on each side is a macro location and a slot within that
location. Removing one location on *both* sides frees a single new word
whose unsigned requests concatenate the two sets of letters.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

variable {X Y D J I : Type} {n t : ℕ}

open Bipartite Sum

abbrev Slot (n b : ℕ) := Fin n × Fin b
abbrev Ports (n b : ℕ) := Slot n b ⊕ Slot n b
abbrev At (b : ℕ) := Fin b × Bool

variable {A : Type} {b h : ℕ}

def layout (b : ℕ) : At b ≃ Fin (b+b) :=
  Fintype.equivOfCardEq (by simp [At,mul_two])

def ports (n b : ℕ) : Ports n b ≃ (Fin n × At b) where
  toFun := Sum.elim (fun z => (z.1,z.2,false)) (fun z => (z.1,z.2,true))
  invFun z := if z.2.2 then inr (z.1,z.2.1) else inl (z.1,z.2.1)
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro ⟨i,j,c⟩; cases c <;> rfl

def newSites (i : Fin (n+1)) : ((Fin n × X) ⊕ X) ≃ (Fin (n+1) × X) :=
  Equiv.ofBijective (Sum.elim (fun z => (skip i z.1,z.2)) (fun x => (i,x))) (by
    constructor
    · rintro (⟨j,u⟩|x) (⟨k,v⟩|y) he <;> simp only [elim_inl,elim_inr,Prod.mk.injEq] at he
      · exact congrArg inl (Prod.ext (skip_inj i he.1) he.2)
      · exact (skip_ne i j he.1).elim
      · exact (skip_ne i k he.1.symm).elim
      · exact congrArg inr he.2
    · rintro ⟨j,x⟩
      rcases split_at i j with rfl|⟨k,rfl⟩
      · exact ⟨inr x,rfl⟩
      · exact ⟨inl (k,x),rfl⟩)

def includeSlot (e : At b ≃ Fin h) (i : Fin (n+1)) :
    (Ports n b ⊕ Fin h) ≃ Ports (n+1) b :=
  (Equiv.sumCongr (ports n b) e.symm).trans ((newSites i).trans (ports (n+1) b).symm)

def book (v : X → Fin b → A) (w : Fin n → X) (z : Slot n b) := v (w z.1) z.2

variable (e : At b ≃ Fin h) (l r : X → Fin b → A)

def bundle (x : X) (j : Fin h) :=
  let z := e.symm j
  (z.2, if z.2 then r x z.1 else l x z.1)

theorem placed (w : Fin (n+1) → X) (i : Fin (n+1)) (z : Ports n b ⊕ Fin h) :
    col (book l w) (book r w) (includeSlot e i z) =
      Sum.elim (col (book l (take i w)) (book r (take i w))) (bundle e l r (w i)) z := by
  rcases z with (z|z)|j
  · rfl
  · rfl
  · change col _ _ ((ports (n+1) b).symm (i, e.symm j)) =
      ((e.symm j).2, if (e.symm j).2 then r (w i) (e.symm j).1 else l (w i) (e.symm j).1)
    generalize e.symm j = z
    rcases z with ⟨s,d⟩
    cases d <;> rfl

theorem twice (x : X) (a : A) :
    pile (fun i => (bundle e l r x i).2) a = pile (l x) a + pile (r x) a := by
  simp only [pile_eq]
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp [bundle,add_comm]

variable [Fintype X] [Fintype A]

def batch (q : Probe.Law X) (tag : X → D) : Batch A X D h where
  μ := q
  tag := tag
  word := bundle e l r
  schedule j := (e.symm j).2
  times _ _ := rfl

theorem twice_mean (q : Probe.Law X) (p : Probe.Law A)
    (hl : ∀ a, avg q (fun x => (pile (l x) a:ℝ)) = b*p.w a)
    (hr : ∀ a, avg q (fun x => (pile (r x) a:ℝ)) = b*p.w a) (a : A) :
    avg q (fun x => (pile (fun i => (bundle e l r x i).2) a:ℝ)) = h*p.w a := by
  have hh : h = b+b := by simpa using Fintype.card_congr (e.symm.trans (layout b))
  simp only [twice,Nat.cast_add,Probe.add,hl,hr]
  rw [show (h:ℝ) = b+b by exact_mod_cast hh]
  ring

end Response.SATGraph.Slate

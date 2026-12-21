module

public import Response.Regular.TwoMarks
public import Mathlib.Data.Fintype.Prod
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [DecidableEq C] [DecidableEq V] {d : ℕ}

abbrev Proposal (V : Type) (d : ℕ) := Bool × V × V × Fin d × Fin d

def options (a b : V → C) (d : ℕ) : Finset (Proposal V d) :=
  univ.filter fun e => a e.2.2.1 = b e.2.1 ∧ (e.1 = true → a e.2.1 = b e.2.2.1)

def markL (e : Proposal V d) := e.2.1
def markR (e : Proposal V d) := if e.1 then e.2.2.1 else e.2.1

def colourSize (a : V → C) (c : C) := (univ.filter fun v => a v = c).card

theorem proposal_deg (a b : V → C) (v : V) (d : ℕ) :
    endpointCount markL markR (options a b d) v ≤ 4 * d^2 * colourSize a (b v) := by
  let t := ((univ : Finset Bool) ×ˢ (univ.filter fun x => a x = b v) ×ˢ
    (univ : Finset (Fin d × Fin d)))
  have tc : t.card = 2 * colourSize a (b v) * (d*d) := by
    simp [t,colourSize, mul_assoc]
  let f : Proposal V d → Bool × V × Fin d × Fin d :=
    fun e => (e.1,e.2.2.1,e.2.2.2)
  let g : Proposal V d → Bool × V × Fin d × Fin d :=
    fun e => (e.1,if e.1 then e.2.1 else e.2.2.1,e.2.2.2)
  have L : ((options a b d).filter fun e => markL e = v).card ≤ t.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨i,x,y,z⟩ h
      obtain ⟨h,hx⟩ := mem_filter.mp h
      change x = v at hx
      subst x
      simpa [t,f] using (mem_filter.mp h).2.1
    · rintro ⟨i,x,y,z⟩ h ⟨i',x',y',z'⟩ h' e
      simp [f] at e
      have p := (mem_filter.mp h).2
      have q := (mem_filter.mp h').2
      simp [markL] at p q
      simp [p,q,e.1,e.2.1,e.2.2]
  have R : ((options a b d).filter fun e => markR e = v).card ≤ t.card := by
    refine card_le_card_of_injOn g ?_ ?_
    · rintro ⟨i,x,y,z⟩ h
      obtain ⟨h,hx⟩ := mem_filter.mp h
      obtain ⟨p,q⟩ := (mem_filter.mp h).2
      cases i <;> simp [markR] at p q hx <;> simp [t,g,← hx,p,q]
    · rintro ⟨i,x,y,z⟩ h ⟨i',x',y',z'⟩ h' e
      have p := (mem_filter.mp h).2
      have q := (mem_filter.mp h').2
      cases i <;> cases i' <;> simp [g,markR] at p q e <;> simp [p,q,e.1,e.2]
  exact (Nat.add_le_add L R).trans_eq (by rw [tc]; ring)

end Response.Regular

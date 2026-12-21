module

public import ERAddRow
@[expose] public section

/-! A short graph test on an attached trial can be evaluated against
the enlarged uniform order up to the loss from marked fresh sockets. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A S I J : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype J]
    {rev : A → A} {w : S → A} {r : I → A} {v : J → A} (hr : Function.Involutive rev)

def orderRead (w : S → A) (r : I → A) (f : Graph S → ℝ) :=
  if _h : Nonempty (BlankOrder rev w r) then
    avg (uniform (BlankOrder rev w r)) (fun d => f (sewBlank hr d).adj)
  else f (Pairing.blank rev w).adj

def attachedRead (P : Pairing rev w) (v : J → A) (f : Graph (S ⊕ J) → ℝ) :=
  if _h : Nonempty (Attachment P v) then
    avg (uniform (Attachment P v)) (fun a => f (P.attach a hr).adj)
  else f (Pairing.blank rev (Sum.elim w v)).adj

def ShortGraph (c : ℝ) (f : Graph S → ℝ) :=
  ∀ g g', f g ≤ f g' + Observation.distance id c
    (fun p : S × S => decide (g p.1 p.2)) (fun p : S × S => decide (g' p.1 p.2))

theorem open_read [Nonempty (BlankOrder rev w r)] (d : BlankOrder rev w r)
    (a : (sewBlank hr d).Attachment v) {r₀ c : ℝ} (hc : 0 ≤ c) (fit : ∀ j,
      (freshStock hr d a (v j):ℝ)+Fintype.card J ≤
      Fintype.card {x // Sum.elim w v x=v j}*r₀)
    (f : Graph (S ⊕ J) → ℝ) (short : ShortGraph c f) :
    avg (uniform (BlankOrder rev w r)) (fun x => attachedRead hr (sewBlank hr x) v f) ≤
      orderRead hr (Sum.elim w v) (Sum.elim r v) f +
        Fintype.card J*r₀*(Fintype.card J*(8*c)) := by
  let hn : Nonempty (BlankOrder rev (Sum.elim w v) (Sum.elim r v)) := ⟨freshOrder hr d a⟩
  have cmp := fresh_open_price hr d a hc fit (fun P => f P.adj) (fun P Q => short _ _)
  rw [orderRead,dite_eq_left hn]
  refine le_trans (le_of_eq (uniform_sewBlank hr d (fun P => attachedRead hr P.val v f))) ?_
  refine le_trans (le_of_eq ?_) cmp
  apply congrArg (avg _)
  funext P
  have yes : Nonempty (Attachment P.val v) := (P.val.has_attachment _).mpr (fun s => by
    rw [P.property,← stock_fresh_eq hr d a]
    exact Nat.le_add_right _ _)
  rw [attachedRead,dite_eq_left yes]

#print axioms open_read
end Response.ERLower

module

public import ERRequestOrder
@[expose] public section

/-! Every compatible ordered injection admits equally many completions. -/
noncomputable section
namespace Response.ERLower.PortPool
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {m : ℕ} {A : Type}
variable (h : ℕ) (rev : A → A) (tag : Slots m → A) (a : Fin (m-h) → A)

def flatten (d : BlankOrder rev tag a) :
    {e // readOrder h rev tag a e = d} ≃
      {e : Shuffle m // ∀ s, e (front m h s) = d.old s} where
  toFun e := ⟨e.val.val, fun s => congrArg (fun z : BlankOrder rev tag a => z.old s) e.property⟩
  invFun e := ⟨⟨e.val,fun s => by rw [e.property]; exact d.label s⟩,
    Pairing.Attachment.ext e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem uniform_read [Nonempty (Extensions h rev tag a)] [Nonempty (BlankOrder rev tag a)]
    (f : BlankOrder rev tag a → ℝ) :
    avg (uniform (Extensions h rev tag a)) (fun e => f (readOrder h rev tag a e)) =
      avg (uniform (BlankOrder rev tag a)) f := by
  apply uniform_image (readOrder h rev tag a) _ f
  intro d d'
  rw [Fintype.card_congr (flatten h rev tag a d),Fintype.card_congr (flatten h rev tag a d')]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair d.old d'.old d.inj d'.inj
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.mulLeft p)
  intro e
  change (∀ s, e (front m h s) = d.old s) ↔ ∀ s, p (e (front m h s)) = d'.old s
  simp only [← hp, p.injective.eq_iff]

end Response.ERLower.PortPool

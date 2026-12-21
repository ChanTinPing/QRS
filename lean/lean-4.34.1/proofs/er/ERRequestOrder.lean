module

public import ERPortReveal
public import Response.ERLower.BlankSew
public import Response.SATGraph.Supply
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section

/-! A request fixes the colours of the visible slots. Remaining sockets
are shuffled freely. The feasibility test includes both orientations. -/
noncomputable section
namespace Response.ERLower.PortPool
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {m : ℕ} {A : Type}

def front (m h : ℕ) (s : Slots (m-h)) : Slots m :=
  (Fin.castLE (Nat.sub_le m h) s.1, s.2)

theorem front_injective (m h : ℕ) : Function.Injective (front m h) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  exact Prod.ext (Fin.ext (congrArg (fun s : Slots m => s.1.val) e)) (congrArg (fun s : Slots m => s.2) e)

variable (h : ℕ) (rev : A → A) (tag : Slots m → A) (a : Fin (m-h) → A)

def fits (e : Shuffle m) : Prop :=
  ∀ s, tag (e (front m h s)) = rev (Pairing.asks rev a s)

abbrev Extensions := {e : Shuffle m // fits h rev tag a e}

def readOrder (e : Extensions h rev tag a) : BlankOrder rev tag a where
  old := e.val ∘ front m h
  inj := e.val.injective.comp (front_injective m h)
  unused := fun _ _ he => he.elim
  label := e.property

theorem extensions_iff :
    Nonempty (Extensions h rev tag a) ↔ Nonempty (BlankOrder rev tag a) := by
  constructor
  · exact fun ⟨e⟩ => ⟨readOrder h rev tag a e⟩
  rintro ⟨d⟩
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (front m h) d.old
    (front_injective m h) d.inj
  exact ⟨⟨e,fun s => by rw [he]; exact d.label s⟩⟩

theorem enough :
    Nonempty (Extensions h rev tag a) ↔ ∀ s,
      Pairing.demand rev (Pairing.asks rev a) s ≤ (Pairing.blank rev tag).stock s :=
  (extensions_iff h rev tag a).trans (Pairing.has_attachment _ _)

theorem fits_partner (hr : Function.Involutive rev) (e : Shuffle m)
    (he : fits h rev tag a e) (x : Slots m) (hx : old h e x) :
    tag (partner e x) = rev (tag x) := by
  let j : Fin (m-h) := ⟨(e.symm x).1.val,hx⟩
  let b := (e.symm x).2
  have eq : e (front m h (j,b)) = x := e.apply_symm_apply x
  have ht := he (j,b)
  rw [eq] at ht
  change tag (e (front m h (j,!b))) = rev (tag x)
  rw [he,ht]
  cases b <;> simp [Pairing.asks,hr _]

end Response.ERLower.PortPool

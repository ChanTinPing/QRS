module

public import Response.ER.Choices
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.ER.Warning.Net
variable {S V C L : Type} (G : Net S V) (m : S → Option C)

def admissible (f : V → C) := G.extendsList m f ∧ ∀ i, f (G.src i) = f (G.dst i) →
  G.exposed m (G.src i) ∧ G.exposed m (G.dst i)
abbrev Extensions := {f // G.admissible m f}

variable {G m} {h : V → Option C}

theorem positive [Fintype V] (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) :
    Nonempty (G.Extensions m) :=
  let ⟨f,hf⟩ := extend H hr
  ⟨⟨f,hf⟩⟩

def Stable (b : V → L) (G : Net S V) (m : S → Option C) :=
  ∀ i, G.residual m i → ¬(G.exposed m (G.src i) ∧ G.exposed m (G.dst i)) →
    b (G.src i) = b (G.dst i)

variable {b : V → L}

def switch (hb : Stable b G m) (v : V) (f g : G.Extensions m) : G.Extensions m := by
  let a (x : V) := if b x = b v then g.val x else f.val x
  have ha : G.extendsList m a := by
    intro x
    unfold a
    split
    · exact g.property.1 _
    exact f.property.1 _
  refine ⟨a,ha,?_⟩
  intro i hi
  by_contra hn
  have hh := hb i ⟨_,ha _,hi.symm ▸ ha _⟩ hn
  simp only [a,hh] at hi
  split at hi
  · exact hn (g.property.2 i hi)
  exact hn (f.property.2 i hi)

def exchange (hb : Stable b G m) (v : V) : Equiv.Perm (G.Extensions m × G.Extensions m) :=
  Function.Involutive.toPerm (f := fun x =>
    (switch hb v x.1 x.2,switch hb v x.2 x.1)) (by
      rintro ⟨f,g⟩
      apply Prod.ext <;> apply Subtype.ext <;> funext w <;>
        by_cases h : b w = b v <;> simp [switch,h])

theorem first (hb : Stable b G m) (v : V) (x : G.Extensions m × G.Extensions m) :
    (exchange hb v x).1.val v = x.2.val v := by
  change (switch hb v x.1 x.2).val v = _
  simp [switch]

theorem outside (hb : Stable b G m) {v w : V} (hn : b w ≠ b v)
    (x : G.Extensions m × G.Extensions m) :
    (exchange hb v x).1.val w = x.1.val w := by
  change (switch hb v x.1 x.2).val w = _
  simp [switch,hn]
end Response.ER.Warning.Net

module

public import Response.Regular.PivotBalance
public import Response.Regular.PivotCoordinates
@[expose] public section

noncomputable section
namespace Response.Regular.Pivot
variable {X A C J : Type} [Fintype X] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype J] {n : ℕ}

def Integral (ports : X → Fin (n+1) → A × A) (edge : J → A × A) :=
  ∃ r : ℕ, ∃ E : ((Fin r → ℤ) × (Option J → ℤ)) ≃ₗ[ℤ] (X → ℤ),
    ∀ v, balance ports edge (E v) = v.2

theorem single (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n)
    (edge : J → Option C × Option C) (live : ∀ i, allowed (edge i).1 (edge i).2)
    (inj : Function.Injective edge) (sep : ∀ i j, edge i ≠ (edge j).swap) :
    Integral (fun x : GoodWord C (n+1) => portPair x.val) edge :=
  coordinates _ (full (one size room) (fun _ => trivial)
    (by intro a; cases a <;> simp [allowed]) live inj sep)

theorem double (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n)
    (edge : J → Labels C × Labels C) (live : ∀ i, compatible (edge i).1 (edge i).2)
    (inj : Function.Injective edge) (sep : ∀ i j, edge i ≠ (edge j).swap) :
    Integral (wordPorts (C:=C) (d:=n)) edge := by
  have b (a : Option C) : allowed a none := by cases a <;> simp [allowed]
  exact coordinates _ (full (two size room) (fun _ => ⟨trivial,trivial⟩)
    (fun _ => ⟨b _,b _⟩) live inj sep)

end Response.Regular.Pivot

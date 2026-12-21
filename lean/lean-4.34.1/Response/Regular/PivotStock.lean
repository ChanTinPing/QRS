module

public import Response.Regular.PivotSoft
public import Response.Regular.Displacement
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

def Stock {X A : Type} (ports : X → Fin (n+1) → A × A) (z : A) (ok : A → A → Prop) :=
  ∀ a, ∃ t : Fin n → A, (a = z → t = fun _ => z) ∧
    ∀ b, ok a b → ∃ x, ∀ i, ports x i = (a,(Fin.cons b t : Fin (n+1) → A) i)

theorem one (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Stock (fun x : GoodWord C (n+1) => portPair x.val) none allowed := by
  intro a
  obtain ⟨t,z,h⟩ := prepare size room a
  refine ⟨t,z,?_⟩
  intro b ok
  obtain ⟨v,u⟩ := h b ok
  exact ⟨⟨_,v⟩,fun i => Prod.ext (u i) rfl⟩

def compatible (a b : Labels C) := allowed a.1 b.1 ∧ allowed a.2 b.2

theorem two (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Stock (wordPorts (C:=C) (d:=n)) (none,none) compatible := by
  intro a
  obtain ⟨t,z,h⟩ := prepare size room a.1
  obtain ⟨s,w,g⟩ := prepare size room a.2
  refine ⟨fun i => (t i,s i),?_,?_⟩
  · intro l
    rw [z (congrArg Prod.fst l),w (congrArg Prod.snd l)]
  intro b ok
  obtain ⟨v,u⟩ := h b.1 ok.1
  obtain ⟨r,q⟩ := g b.2 ok.2
  refine ⟨(⟨_,v⟩,⟨_,r⟩),fun i => Prod.ext (Prod.ext (u i) (q i)) ?_⟩
  cases i using Fin.cases <;> simp [wordPorts,doublePort]

end Response.Regular.Pivot

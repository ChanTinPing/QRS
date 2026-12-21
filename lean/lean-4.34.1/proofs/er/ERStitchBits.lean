module

public import ERStitchPrice
public import ERGraphSize
@[expose] public section

/-! The two guards only see the public record, graph and ordered
suffix. A one-hot representation of each endpoint pair suffices. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

abbrev LabelLog (l : ℕ) (A : Type) (n t : ℕ) := (Fin n → Z l) × Message l A n t

abbrev MarkedLog (l : ℕ) (A : Type) (n t : ℕ) :=
  (LabelLog l A n t × Graph (Slots (n*B l))) × (Fin (B l) → Slots (n*B l) × Slots (n*B l))

abbrev MarkBits (l : ℕ) (A : Type) (n t : ℕ) :=
  Digits l A n t ⊕ Fin (B l) × Slots (n*B l) × Slots (n*B l)

variable {l n t : ℕ} {A : Type}

def recordBits (p : MarkedLog l A n t) : MarkBits l A n t → Bool
  | .inl (.inl (j,z)) => decide (p.1.1.1 j = z)
  | .inl (.inr (.inl (x,y))) => decide (p.1.2 x y)
  | .inl (.inr (.inr none)) => p.1.1.2.isSome
  | .inl (.inr (.inr (some (j,a)))) => decide (p.1.1.2.map (fun v => v j) = some a)
  | .inr (i,v) => decide (p.2 i = v)

theorem record_inj : Function.Injective (recordBits (l:=l) (A:=A) (n:=n) (t:=t)) := by
  rintro ⟨⟨⟨z,o⟩,g⟩,p⟩ ⟨⟨⟨z',o'⟩,g'⟩,p'⟩ e
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · funext i
    simpa [recordBits] using congrFun e (.inl (.inl (i,z' i)))
  · have eq := congrFun e (.inl (.inr (.inr none)))
    cases o <;> cases o' <;> simp [recordBits] at eq ⊢
    rename_i f v
    funext j
    simpa [recordBits] using congrFun e (.inl (.inr (.inr (some (j,v j)))))
  · funext x y
    apply propext
    simpa [recordBits] using congrFun e (.inl (.inr (.inl (x,y))))
  · funext i
    simpa [recordBits] using congrFun e (.inr (i,p' i))

theorem record_count (l n t : ℕ) (A : Type) [Fintype A] :
    Fintype.card (MarkBits l A n t) ≤ (1+B l)*Fintype.card (Digits l A n t) := by
  have he : Fintype.card (Slots (n*B l) × Slots (n*B l)) ≤ Fintype.card (Digits l A n t) := by
    exact Fintype.card_le_of_injective (fun v => Sum.inr (Sum.inl v))
      (Sum.inr_injective.comp Sum.inl_injective)
  unfold MarkBits
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,add_mul,one_mul]
  exact add_le_add le_rfl (Nat.mul_le_mul_left _ he)

end Response.ERLower.Macro

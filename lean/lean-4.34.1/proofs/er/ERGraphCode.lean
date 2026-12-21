module

public import ERGraphLog
@[expose] public section

/-! Quadratic bit representation of the public record. The graph
relation costs one bit per ordered pair of sockets. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

abbrev Printed (l : ℕ) (A : Type) (n h t : ℕ) :=
  Visible (Z l) (B l) h n × Message l A n t

abbrev Digits (l : ℕ) (A : Type) (n t : ℕ) :=
  (Fin n × Z l) ⊕ (Slots (n*B l) × Slots (n*B l)) ⊕
    Option (Fin t × (Slots (n*B l) × A) × Bool)

variable {l n h t : ℕ} {A : Type}

def bits (p : Printed l A n h t) : Digits l A n t → Bool
  | .inl (j,z) => decide (p.1.1 j = z)
  | .inr (.inl (x,y)) => decide (toGraph p.1.2 x y)
  | .inr (.inr none) => p.2.isSome
  | .inr (.inr (some (j,a))) => decide (p.2.map (fun v => v j) = some a)

theorem bits_inj : Function.Injective (bits (l:=l) (A:=A) (n:=n) (h:=h) (t:=t)) := by
  rintro ⟨⟨z,g⟩,o⟩ ⟨⟨z',g'⟩,o'⟩ e
  refine Prod.ext (Prod.ext ?_ (toGraph_inj ?_)) ?_
  · funext i
    simpa [bits] using congrFun e (.inl (i,z' i))
  · funext x y
    apply propext
    simpa [bits] using congrFun e (.inr (.inl (x,y)))
  · have eq := congrFun e (.inr (.inr none))
    cases o <;> cases o' <;> simp [bits] at eq ⊢
    rename_i f g
    funext j
    simpa [bits] using congrFun e (.inr (.inr (some (j,g j))))

theorem digits_count (l n t : ℕ) (A : Type) [Fintype A] :
    Fintype.card (Digits l A n t) =
      n*(l+1) + ((2*(n*B l))^2 + (t*(2*(n*B l)*Fintype.card A*2)+1)) := by
  simp [Digits,Z,Profile.Slots]
  ring

end Response.ERLower.Macro

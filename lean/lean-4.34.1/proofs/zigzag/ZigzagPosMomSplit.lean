module

public import ZigzagPosMomExchange
@[expose] public section

/-! Disintegration of a test over the edges outside a residual vertex set. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def split (h : V.card = x) : Graph n ≃ Graph x × Outside V :=
  Equiv.ofBijective _ (split_bijective h)

def conditional (h : V.card = x) (t : Graph n → ℝ) (G : Graph x) :=
  finiteMean fun B : Outside V => t ((split h).symm (G,B))

theorem conditional_unit (h : V.card = x) {t : Graph n → ℝ}
    (ht : ∀ X, 0 ≤ t X ∧ t X ≤ 1) (G : Graph x) :
    0 ≤ conditional h t G ∧ conditional h t G ≤ 1 := by
  have : Nonempty (Outside V) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  constructor
  · rw [← avg_const (I:=Outside V) 0]
    exact avg_mono fun _ => (ht _).1
  rw [← avg_const (I:=Outside V) 1]
  exact avg_mono fun _ => (ht _).2

theorem conditional_mean (h : V.card = x) (t : Graph n → ℝ) (a : Graph x → ℝ) :
    finiteMean (fun G => a G * conditional h t G) =
      finiteMean (fun X => a (project h X)*t X) := by
  have ht := Fintype.sum_equiv (split h) (fun X => a (project h X)*t X)
    (fun P => a P.1*t ((split h).symm P)) (fun X => by rw [Equiv.symm_apply_apply];rfl)
  rw [Fintype.sum_prod_type] at ht
  unfold conditional finiteMean
  rw [ht,Fintype.card_congr (split h),Fintype.card_prod,Nat.cast_mul]
  simp only [← mul_sum,← mul_div_assoc,← sum_div]
  ring

#print axioms conditional_mean

end CountGate

end Response.Zigzag.Replica.FibreRepair

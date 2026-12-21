module

public import ZigzagPosMomSpendAux
public import ZigzagPosMomBlockLift
public import ZigzagPosMomSplit
public import ZigzagPosMomAppend
@[expose] public section

/-! Repair uses one extra colour for each damaged internal edge.
The signed tilt enters only through the local absence bound. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

variable {K r : ℕ} {T Y₀ : Finset (Label n (b+1))}


private theorem at_half {I : Type} [Fintype I] (u t a : I → ℝ)
    (e : ∀ X, a X = u X / Fintype.card I) :
    finiteMean (fun X => u X*t X) = 2 * ∑ X, (a X/2)*t X := by
  rw [finiteMean,sum_div,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [e]
  ring

theorem conditional_uncut (h : V.card = x) (t : Graph n → ℝ) :
    finiteMean (fun G => uncut b k f P G * CountGate.conditional h t G) =
      2 * ∑ X, (ambientMass h b k f P X/2)*t X := by
  exact (conditional_mean h t (uncut b k f P)).trans
    (at_half (fun X => uncut b k f P (project h X)) t (ambientMass h b k f P) (uncut_map h b k f P))

theorem spend (h : V.card = x) (eq : V = left T ∅) (small : T ⊆ Y₀)
    (p : P ∈ parts univ (b+1) P.card) (budget : P.card + T.card ≤ K)
    (ab : LocalAbsence (b+1) ((internal P).map (edge h)) (fun G => ambientMass h b k f P G/2)) :
    finiteMean (fun G => uncut b k f P G * CountGate.conditional h (graphTest Y₀ (fun H => K+r < chi H)) G) ≤
      2 * meanDamage Y₀ (internal (liftBlocks h P)) (fun G => ambientMass h b k f P G/2) / ((r:ℝ)+1) := by
  let ν (G : Graph n) := ambientMass h b k f P G/2
  rw [conditional_uncut]
  have hp : liftBlocks h P ∈ parts (left T ∅) (b+1) P.card := by
    rw [← eq];exact lift_parts h p
  have support (X : Graph n) (bad : ¬Disjoint X.val (internal (liftBlocks h P))) : ν X = 0 := by
    rw [lift_internal] at bad
    unfold ν ambientMass
    rw [ambient_support h b k f P X bad,zero_div,zero_div,zero_div]
  have bound := spend_aux (r:=r) _ ν hp small budget ab.nonneg support
  rw [mul_div_assoc 2 _ ((r:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)

#print axioms spend

end CountGate

end Response.Zigzag.Replica.FibreRepair


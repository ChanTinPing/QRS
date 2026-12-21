module

public import ZigzagRepairNextLambdaTrial
public import ZigzagMenuLong
public import ZigzagPosMomSide
@[expose] public section

/-! Charge the complete right-hand sum against the common paid
budget and the matching distance on the actual residual blocks. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

set_option maxHeartbeats 1000000 in
theorem long_average (Z : Finset (Label n (c+1))) (a : I → Trial G (c+1) K room)
    (α : I → ℝ) (nn : ∀ i, 0 ≤ α i) (mass : ∑ i, α i = 1) (ht : 3*tolerance n ≤ 1/2)
    (hd : ∀ i, Discrepancy Z (a i).V (a i).P) (hs : ∀ i, Supports Z (a i).V (a i).P)
    (w : SlotScale c m D) (wide : Witness.Wide c x)
    (p : ∀ i, Shape (a i).P c g) (pr : ∀ i, Profile (a i).P c upper)
    (eq : ∀ i j u, (classes (a i).P u).card = (classes (a j).P u).card)
    (hp : ∀ i, OnResidue (a i).P (a i).V x c t f)
    (dist : ∀ i, nearby (a i).V (fun j => (a j).V) α ≤ R)
    (pay : ∀ i, Paid (a i).P c D R δ)
    (F : ∀ i j, (a i).Site → (a j).Site → ℝ)
    (bound : ∀ i j, ∀ σ ∈ sites Z (a i).V (a i).P, ∀ τ ∈ sites Z (a j).V (a j).P,
      (a i).farPairs (a j) m D σ τ →
      F i j σ τ ≤ (2:ℝ)^((internal ((a i).blocksAt σ) ∩ internal ((a j).blocksAt τ)) \ Zigzag.holes Z).card *
        exp ((internal (a j).P).card*Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ))) :
    ∀ i, (∑ j, α j * (∑ σ ∈ sites Z (a i).V (a i).P, siteMass Z (a i).P σ *
      ∑ τ ∈ sites Z (a j).V (a j).P, siteMass Z (a j).P τ *
        (if (a i).farPairs (a j) m D σ τ then F i j σ τ else 0))) ≤ δ := by
  intro i
  let P := (a i).P
  let C := 2*exp (2*(n:ℝ)^(0.21:ℝ))
  let L j := largeBound P c (holeLimit n) D ((a i).V \ (a j).V).card
  have vol : points (a i).P = x := by
    rw [points_eq (p i).dis,(mem_filter.mp (a i).partition).2.2.1]
    exact (hp i).size
  refine le_trans (b:=∑ j, α j * (C * L j)) ?_ ?_
  · apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (long_trial Z (a i) (a j) ht (hd j) (hs i) (hs j)
      (p i) (p j) w (pr i) (by rwa [vol]) (hp i).sub (hp j).sub
      ((hp i).size.trans vol.symm) ((hp j).size.trans vol.symm) (eq i j) (F i j) (bound i j)) (nn j)
  let A := (P.card+1:ℝ)*exp (slotExponent c D)
  let B := (2:ℝ)^(holeLimit n)*Witness.discount (points P) c
  have agg : (∑ j, α j * (C * L j)) =
      C * (A * (B + nearby (a i).V (fun j => (a j).V) α / expectedPartitions c P)) := by
    unfold L largeBound nearby longFactor A B
    simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul]
    rw [sum_div,mul_sum,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
  rw [agg]
  refine le_trans ?_ (pay i)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right (dist i) (expectedPartitions_pos c P).le) _)
    (by unfold A; positivity)) (by unfold C; positivity)

#print axioms long_average
end Transition

end Response.Zigzag.Replica.FibreRepair

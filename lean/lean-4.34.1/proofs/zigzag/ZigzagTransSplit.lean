module

public import ZigzagTransSides
public import ZigzagTransShortInterface
public import ZigzagRepairNextCrossOcc
@[expose] public section

/-! Two directions suffice. Large occupancies can be charged to
either tail, and small occupancies are symmetrized by AM–GM. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


theorem oriented_amgm (Z : Finset (Label n (c+1))) (W V : Block n)
    (P Q : Finset (Block n)) (x f : ℕ) (η : ℝ) :
    2*((2:ℝ)^((internal P ∩ internal Q) \ Zigzag.holes Z).card *
      exp (centered W V x f - score P V x f - score Q W x f + η)) ≤
      oriented Z W V P Q x f η + oriented Z V W Q P x f η := by
  unfold oriented
  rw [inter_comm (internal Q),show centered V W x f = centered W V x f from by
    unfold centered; rw [inter_comm],← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := score_amgm (centered W V x f + η) (score P V x f) (score Q W x f)
  rw [show centered W V x f + η - score P V x f - score Q W x f =
    centered W V x f - score P V x f - score Q W x f + η by ring,
    show centered W V x f + η - 2*score P V x f =
      centered W V x f - 2*score P V x f + η by ring,
    show centered W V x f + η - 2*score Q W x f =
      centered W V x f - 2*score Q W x f + η by ring] at e
  exact e

theorem cell_band {l : ℕ} (p : P ∈ parts W (c+1) k) (q : Q ∈ parts V (c+1) l)
    (σ : Equiv.Perm V) (vx : x ≤ n) (occ : cellOccupancy (crossCells V P Q σ) ≤ crossLimit x) :
    ((internal P ∩ internal (rename σ.symm Q)).card:ℝ) ≤ bandCap n (c+1) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (cross_count p q σ occ)
  rw [Nat.cast_mul] at h
  unfold bandCap
  refine h.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ c)) ?_ (by positivity) (by positivity))
  exact (Nat.floor_le (show 0 ≤ (x:ℝ)^(0.445:ℝ) by positivity)).trans
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr vx) (by norm_num))

theorem split_side {l : ℕ} (p : P ∈ parts W (c+1) k) (q : Q ∈ parts V (c+1) l)
    (σ : Equiv.Perm W) (τ : Equiv.Perm V) (vx : x ≤ n) (f : ℕ) (η F : ℝ)
    (lo : ((internal (rename σ.symm P) ∩ internal (rename τ.symm Q)).card:ℝ) ≤ bandCap n (c+1) →
      F ≤ (2:ℝ)^((internal (rename σ.symm P) ∩ internal (rename τ.symm Q)) \ Zigzag.holes Z).card *
        exp (centered W V x f - score (rename σ.symm P) V x f - score (rename τ.symm Q) W x f + η))
    (hi : F ≤ largeTerm (rename σ.symm P) (rename τ.symm Q)) :
    2*F ≤ side Z W V (rename σ.symm P) Q x f η τ + side Z V W (rename τ.symm Q) P x f η σ := by
  by_cases e : cellOccupancy (crossCells V (rename σ.symm P) Q τ) ≤ crossLimit x
  · by_cases d : cellOccupancy (crossCells W (rename τ.symm Q) P σ) ≤ crossLimit x
    · rw [side,side,ite_eq_left e,ite_eq_left d]
      exact (mul_le_mul_of_nonneg_left (lo (cell_band (Slots.legal σ.symm p) q τ vx e))
        (by norm_num : (0:ℝ) ≤ 2)).trans (oriented_amgm _ _ _ _ _ _ _ _)
    refine le_add_of_nonneg_of_le (side_nn _ _ _ _ _ _ _ _ _) ?_
    rw [side,ite_eq_right d,largeTerm,inter_comm]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  refine le_add_of_le_of_nonneg ?_ (side_nn _ _ _ _ _ _ _ _ _)
  rw [side,ite_eq_right e]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)
#print axioms split_side

end Response.Zigzag.Replica.FibreRepair.Transition
end

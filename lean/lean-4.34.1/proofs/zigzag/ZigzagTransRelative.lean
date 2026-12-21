module

public import ZigzagTransCross
public import ZigzagTransAssembly
@[expose] public section

/-! The graph cost of the sparse, cutoff, and large-overlap
terms, in the same normalization as the conditional budget. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


variable {v : Graph n → ℝ} {a d e L : ℝ}

def Below (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) (a : ℝ) :=
  (fibre Y).card * exp a ≤ norm Y E w

def Above (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) (a : ℝ) :=
  norm Y E w ≤ (fibre Y).card * exp a

theorem Below.positive (h : Below Y E w a) (p : (0:ℝ) < (fibre Y).card) :
    0 < norm Y E w := (mul_pos p (exp_pos _)).trans_le h

theorem relative_short (p : (0:ℝ) < (fibre Y).card)
    (h : Below Y E w a) (h' : Below Y F v d) (hh : Above Y (E ∪ F) (fun X => w X * v X) e) :
    (fibre Y).card * ratio Y E F w v ≤ exp (e-a-d) := by
  have n₁ := h.positive p
  have n₂ := h'.positive p
  rw [ratio,← mul_div_assoc,div_le_iff₀ (mul_pos n₁ n₂)]
  refine (mul_le_mul_of_nonneg_left hh p.le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul h h' (mul_pos p (exp_pos _)).le n₁.le)
      (exp_pos _).le))
  rw [exp_sub,exp_sub]
  exact le_of_eq (by field_simp)

theorem relative_cutoff (p : (0:ℝ) < (fibre Y).card)
    (h : Below Y E w a) (hh : Above Y E (fun X => w X ^ 2) d) :
    tailCost Y E w (exp L) ≤ exp (d-a-L) := by
  rw [tailCost,div_le_iff₀ (mul_pos (h.positive p) (exp_pos _))]
  refine le_trans hh (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (exp_pos _).le) (exp_pos _).le))
  rw [exp_sub,exp_sub]
  exact le_of_eq (by field_simp)

theorem relative_long (p : (0:ℝ) < (fibre Y).card) (h : Below Y F v d) :
    (fibre Y).card * largeCost Y E F v (exp L) ≤
      exp (L-d) / (2:ℝ)^unshared Y E F := by
  rw [largeCost,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (h.positive p)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [exp_sub]
  exact le_of_eq (by field_simp)
#print axioms relative_short

end Response.Zigzag.Replica.FibreRepair.Transition
end

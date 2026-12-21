module

public import ZigzagTransActivity
@[expose] public section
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

variable {Q : Finset (Block n)}

def pairCharge (V : Block n) (P : Finset (Block n)) (f : ℕ) :=
  2*(pairRows V (fun i : P => i.val):ℝ)*f/(V.card:ℝ)^2

theorem single_column (V : Block n) (P Q : Finset (Block n)) (j : Q) :
    byColumn cellColumn ((slotCells V P Q).filter (fun c => (cellVertices c).card = 2))
      (activity V P Q) j ≤ pairCharge V P (j.val.card.choose 2) := by
  let cols := fun a : Q => if a = j then j.val else ∅
  have e : pairColumns cols = j.val.card.choose 2 := by
    unfold pairColumns
    have h (a : Q) : (cols a).card.choose 2 = if a = j then j.val.card.choose 2 else 0 := by
      unfold cols
      split <;> simp
    simp_rw [h]
    simp
  have upper := cellActivity_sum_two V (fun i : P => i.val) cols
  rw [e] at upper
  refine le_trans ?_ upper.le
  apply sum_le_sum
  intro c _
  split
  · rename_i h
    have eq : cols (cellColumn c) = (cellColumn c).val := by rw [h]; simp [cols]
    unfold activity cellActivity cellSlotNumerator overlapWeight
    rw [eq]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (by unfold cellSlotNumerator; positivity)) (by positivity)

theorem charge_max (V : Block n) (P Q : Finset (Block n)) (j : Q)
    {z : ℝ} (upper : ∑ c ∈ slotCells V P Q, activity V P Q c ≤
      pairCharge V P (pairColumns (fun j : Q => j.val)) + z) :
    byColumn cellColumn (slotCells V P Q) (activity V P Q) j ≤
      pairCharge V P (j.val.card.choose 2) + z := by
  let C := slotCells V P Q
  let a := activity V P Q
  let q (c : CellWitness P Q (Fin n)) := (cellVertices c).card = 2
  have lo : ∑ c ∈ C.filter q, a c = pairCharge V P (pairColumns (fun j : Q => j.val)) :=
    cellActivity_sum_two V (fun i : P => i.val) (fun j : Q => j.val)
  have tot := sum_filter_add_sum_filter_not C q a
  have h : ∑ c ∈ C.filter (fun c => ¬q c), a c ≤ z := by
    rw [lo] at tot
    exact le_of_add_le_add_left (tot.le.trans upper)
  unfold byColumn
  rw [← sum_filter_add_sum_filter_not C q]
  refine add_le_add (single_column V P Q j) (le_trans (sum_le_sum ?_) h)
  intro c _
  split
  · exact le_rfl
  exact activity_nn _ _ _ _
#print axioms charge_max

end Response.Zigzag.Replica.FibreRepair.Transition
end

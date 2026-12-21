module

public import ZigzagTransCommon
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

def slotCells (V : Block n) (P Q : Finset (Block n)) :=
  cellCatalogue (J:=Q) V (fun i : P => i.val)

def activity (V : Block n) (P Q : Finset (Block n)) :=
  cellActivity (I:=P) V (fun j : Q => j.val) overlapWeight

theorem activity_nn (V : Block n) (P Q : Finset (Block n)) (c : CellWitness P Q (Fin n)) :
    0 ≤ activity V P Q c := by
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (by unfold cellSlotNumerator; positivity)) (by positivity)

def highCharge (x b t : ℕ) :=
  (∑ j ∈ Ico 3 b, scaledPlacementTerm x b j) + (t:ℝ)^2/expected x b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem charge_total (V : Block n) (P Q : Finset (Block n))
    (hb : 3 ≤ b) (hv : b < V.card)
    (rv : ∀ D ∈ P, D ⊆ V) (cv : ∀ D ∈ Q, D ⊆ V)
    (rc : ∀ D ∈ P, D.card ≤ b) (cc : ∀ D ∈ Q, D.card ≤ b)
    (rd : (P : Set (Block n)).PairwiseDisjoint id) (cd : (Q : Set (Block n)).PairwiseDisjoint id)
    (rt : (topBlocks P b).card ≤ m) (ct : (topBlocks Q b).card ≤ m) :
    (∑ c ∈ slotCells V P Q, activity V P Q c) ≤
      2*(pairRows V (fun i : P => i.val):ℝ)*(pairColumns (fun j : Q => j.val):ℝ)/(V.card:ℝ)^2 +
        highCharge V.card b m := by
  let C := slotCells V P Q
  let T := C.filter fun c => (cellVertices c).card = b
  let R := residualCatalogue V P Q b
  have e : C = R ∪ T := by
    ext c
    simp only [R,T,residualCatalogue,mem_union,mem_filter]
    have sz (h : c ∈ C) : (cellVertices c).card ≤ b :=
      (card_le_card (((cellCatalogue_mem V (fun i : P => i.val) c).mp h).1.trans inter_subset_left)).trans
        (rc _ (cellRow c).property)
    exact ⟨fun h => (lt_or_eq_of_le (sz h)).imp (fun a => ⟨h,a⟩) (fun a => ⟨h,a⟩),
      fun h => h.elim And.left And.left⟩
  have dis : Disjoint R T := disjoint_left.mpr fun _ hc ht =>
    (mem_filter.mp hc).2.ne (mem_filter.mp ht).2
  change (∑ c ∈ C, activity V P Q c) ≤ _
  rw [e,sum_union dis,highCharge,← add_assoc]
  refine add_le_add (residualActivity_le V P Q hb hv rv cv rc cc rd cd) ?_
  have h := topActivity_product_le_general P Q (by omega : 2 ≤ b) hv.le rv rc cc (β:=0)
  simp only [mul_zero,exp_zero,one_mul] at h
  refine h.trans ?_
  rw [sq (m:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr rt) (Nat.cast_le.mpr ct)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by unfold expected; positivity)

#print axioms charge_total

end Response.Zigzag.Replica.FibreRepair.Transition
end

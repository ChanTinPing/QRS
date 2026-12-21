module

public import ZigzagPosMomLedgerValid
@[expose] public section

/-! The cross term of the two edge fields on the shared residual
vertex set. The missing forced edges incur only a local correction. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem common_eq (Y : Finset (Label n b)) (E F : ER.Edges n) :
    commonFree Y E F = (E ∩ F) \ Zigzag.holes Y := by
  ext e; simp only [commonFree,mem_inter,Finset.mem_sdiff]; tauto

theorem product_eq (V W : Block n) (f j : ℕ) :
    (∑ e ∈ ER.pairs n, slotField V f e * slotField W j e / 4) =
      localT V.card f * localT W.card j * (inside (V ∩ W)).card := by
  have eq : (ER.pairs n).filter (fun e => e ∈ inside V ∧ e ∈ inside W) = inside (V ∩ W) := by
    ext e
    simp only [mem_filter,inside,ER.pairs,mem_product,mem_inter,mem_univ]
    tauto
  have per (e : Fin n × Fin n) : slotField V f e * slotField W j e / 4 =
      if e ∈ inside V ∧ e ∈ inside W then localT V.card f * localT W.card j else 0 := by
    unfold slotField
    split_ifs <;> first | tauto | ring
  simp only [per,← sum_filter,eq,sum_const,nsmul_eq_mul]
  ring

theorem mixed_cap (Y : Finset (Label n b)) (E F : ER.Edges n)
    (a : Small t (driftCap n)) (d : Small u (driftCap n)) :
    correction Y E F t u ≤ (n:ℝ)^2*(driftCap n)^2 := by
  have x : 0 ≤ ∑ e ∈ F \ (E ∪ Zigzag.holes Y), t e := sum_nonneg fun i _ => a.nn i
  have y : 0 ≤ ∑ e ∈ E \ (F ∪ Zigzag.holes Y), u e := sum_nonneg fun i _ => d.nn i
  unfold correction
  refine le_trans (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg x y)) (by norm_num))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((pair_count_upper n).trans (half_le_self (sq_nonneg _))) (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => ?_
  rw [sq]
  exact (div_le_self (mul_nonneg (a.nn _) (d.nn _)) (by norm_num)).trans
    (mul_le_mul (a.lim _) (d.lim _) (d.nn _) a.hr)

theorem subcharge (V : Block n) (f : ℕ) (E F H : ER.Edges n) :
    2*localT V.card f * (F ∩ inside V).card ≤
      (∑ e ∈ F \ (E ∪ H), slotField V f e) +
      2*localT V.card f * (((E ∩ F).card:ℝ) + (F ∩ H).card) := by
  have sub : F ∩ inside V ⊆ (F \ (E ∪ H)) ∩ inside V ∪ ((E ∩ F) ∪ (F ∩ H)) := by
    intro e he
    simp only [mem_inter,mem_union,Finset.mem_sdiff] at *
    tauto
  have cnt : ((F ∩ inside V).card:ℝ) ≤ (((F \ (E ∪ H)) ∩ inside V).card:ℝ) +
      (((E ∩ F).card:ℝ)+(F ∩ H).card) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [slotField,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left cnt
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (localT_nonneg _ _))).trans_eq (by ring)

#print axioms product_eq
#print axioms subcharge

end Response.Zigzag.Replica.FibreRepair.Transition

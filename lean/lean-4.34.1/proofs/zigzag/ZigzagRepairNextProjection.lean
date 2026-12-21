module

public import ZigzagRepairTransfer
public import ZigzagRepairCompletion
public import ZigzagDamageTail
@[expose] public section

/-! The fresh law for a weighted colouring term is a law on the entire graph.
Project it to the ordered free bits only after testing the repair kernel. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

def readBits (F R : ER.Edges n) := bitsOn F.toList (fun e => decide (e ∈ R))

private theorem readBits_bijective (F : ER.Edges n) :
    Function.Bijective (fun R : ↥F.powerset => readBits F R.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro R S same
    apply Subtype.ext
    ext e
    by_cases he : e ∈ F
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_toList.mpr he)
      have x := congrFun same i
      change decide (F.toList.get i ∈ R.val) = decide (F.toList.get i ∈ S.val) at x
      simpa using x
    · exact iff_of_false (fun h => he (mem_powerset.mp R.property h))
        (fun h => he (mem_powerset.mp S.property h))
  · rw [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      length_toList]

theorem readBits_sum (F : ER.Edges n) (sub : F ⊆ ER.pairs n)
    (f : (Fin F.toList.length → Bool) → ℝ) :
    (∑ X : Graph n, f (readBits F X.val)) =
      (2:ℝ)^(ER.pairs n \ F).card * ∑ z, f z := by
  let p (R : ER.Edges n) := f (readBits F R)
  let A := ER.pairs n \ F
  have same (R : ER.Edges n) : p (R \ A) = p R := by
    apply congrArg f
    funext i
    have h : F.toList.get i ∈ F := mem_toList.mp (List.get_mem _ _)
    have ha : F.toList.get i ∉ A := fun hx => (mem_sdiff.mp hx).2 h
    change decide (F.toList.get i ∈ R \ A) = decide (F.toList.get i ∈ R)
    simp only [mem_sdiff,ha,not_false_eq_true,and_true]
  have erase := Zigzag.sum_erase p (show A ⊆ ER.pairs n from sdiff_subset)
  simp only [same,show ER.pairs n \ A = F from Finset.sdiff_sdiff_eq_self sub] at erase
  change (∑ X : Graph n, p X.val) = _
  rw [graph_sum,erase,← sum_attach]
  exact congrArg ((2:ℝ)^A.card * ·) (Fintype.sum_equiv
    (Equiv.ofBijective _ (readBits_bijective F)) (fun R => p R.val) f (fun _ => rfl))

theorem readBits_mean (F : ER.Edges n) (sub : F ⊆ ER.pairs n)
    (f : (Fin F.toList.length → Bool) → ℝ) :
    finiteMean (fun X : Graph n => f (readBits F X.val)) = finiteMean f := by
  have h := readBits_sum F sub (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold finiteMean
  rw [readBits_sum F sub,h,mul_div_mul_left _ _ (by positivity)]

def graphTest (Y : Finset (Label n b)) (event : Graph n → Prop) (X : Graph n) : ℝ :=
  ∑ G, if event G then repairKernel Y X G else 0

theorem graphTest_mean (Y : Finset (Label n b)) (event : Graph n → Prop) :
    finiteMean (graphTest Y event) = (((fibre Y).filter event).card:ℝ) / (fibre Y).card := by
  rw [← repairEvent_mean,← readBits_mean (ER.pairs n \ Zigzag.holes Y) sdiff_subset]
  congr 1
  funext X
  simp only [graphTest,repairEvent,sum_div,ite_div,zero_div]
  rfl

theorem graphTest_unit (Y : Finset (Label n b)) (h : (fibre Y).Nonempty)
    (event : Graph n → Prop) (X : Graph n) :
    0 ≤ graphTest Y event X ∧ graphTest Y event X ≤ 1 := by
  unfold graphTest
  rw [← sum_filter]
  exact ⟨sum_nonneg fun G _ => repairKernel_nonneg _ _ _,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun G _ _ =>
      repairKernel_nonneg _ _ _)).trans_eq (repairKernel_total Y h X)⟩

#print axioms graphTest_mean

end Response.Zigzag.Replica.FibreRepair

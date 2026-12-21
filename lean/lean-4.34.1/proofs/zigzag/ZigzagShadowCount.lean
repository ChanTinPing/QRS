module

public import ZigzagShadowLift
public import ZigzagRepairCompletion
@[expose] public section

/-! Only smaller independent sets touching a forced hole can be created
by conditional repair. Count them under the actual conditional law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue FibreRepair
variable {n b : ℕ} {Y : Finset (Label n (b+1))} {X G : Graph n}

def affected (Y : Finset (Label n (b+1))) (G : Graph n) :=
  (seen G b).filter (touched Y)

theorem keep (h : repairKernel Y X G ≠ 0) :
    X.val \ Zigzag.holes Y ⊆ G.val := by
  let F := ER.pairs n \ Zigzag.holes Y
  have hn : jointMass Y F.toList ∅ (Zigzag.holes Y) (bitsOn F.toList (fun e => decide (e ∈ X.val))) G ≠ 0 :=
    (div_ne_zero_iff.mp h).1
  intro e he
  obtain ⟨hx,hy⟩ := mem_sdiff.mp he
  have hf : e ∈ F := mem_sdiff.mpr ⟨mem_powerset.mp X.property hx,hy⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_toList.mpr hf)
  exact jointMass_preserves _ _ _ _ _ _ hn i (decide_eq_true hx)

theorem count_le (h : repairKernel Y X G ≠ 0) :
    count b G ≤ count b X + (affected Y G).card := by
  have hs : seen G b ⊆ seen X b ∪ affected Y G := by
    intro t ht
    by_cases hh : touched Y t
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,hh⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩)
    intro e he he'
    have hz := disjoint_left.mp (not_not.mp hh) he'
    exact disjoint_left.mp (mem_filter.mp ht).2 (keep h (mem_sdiff.mpr ⟨he,hz⟩)) he'
  exact (card_le_card hs).trans (card_union_le _ _)

theorem affected_mass (Y : Finset (Label n (b+1))) :
    (∑ G ∈ fibre Y, ((affected Y G).card:ℝ)) ≤ (fibre Y).card * ∑ t, cost Y t := by
  let f (G : Graph n) (t : Label n b) := if touched Y t then
    (if Disjoint G.val (inside t.val) then (1:ℝ) else 0) else 0
  have he (G : Graph n) : ((affected Y G).card:ℝ) = ∑ t, f G t := by
    unfold f
    rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext t
    simp only [affected,mem_filter,mem_univ,true_and]
    change t ∈ (univ.filter (fun t : Label n b => Disjoint G.val (inside t.val))) ∧ _ ↔ _
    simp only [mem_filter,mem_univ,true_and,and_comm]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun t _ => ?_
  unfold f cost
  by_cases ht : touched Y t
  · simp only [ite_eq_left ht]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,mul_one]
    exact conditional Y _ (inside_subset _)
  simp [ht]

theorem conditional_tail (Y : Finset (Label n (b+1))) {L ε : ℝ} (hL : 0 < L)
    (hh : (0:ℝ) < ((n-b-Y.card:ℕ):ℝ))
    (he : (b+1:ℝ)*2^b*Hazard.dirt Y ≤ ((n-b-Y.card:ℕ):ℝ)*(L*ε)) :
    (((fibre Y).filter (fun G => L < (affected Y G).card)).card:ℝ) ≤
      (fibre Y).card * ε := by
  have h := le_of_mul_le_mul_left ((charge Y).trans he) hh
  apply le_of_mul_le_mul_right _ hL
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum fun G hG => (mem_filter.mp hG).2.le).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun G _ _ => by positivity)).trans ?_
  exact (affected_mass Y).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

#print axioms count_le
#print axioms conditional_tail
end Response.Zigzag.Replica.Shadow

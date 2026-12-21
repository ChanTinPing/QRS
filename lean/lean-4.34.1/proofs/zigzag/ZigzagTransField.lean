module

public import ZigzagTransLaw
public import ZigzagSignedFieldExpansion
public import ZigzagConditionalTagBound
@[expose] public section

/-! Complementing the edge cube gives an exact finite expression for
the likelihood. The avoidance probability is on the full cube, so a
common initial list can be cancelled when the forced set changes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}



def pending (Y : Finset (Label n b)) := univ \ Y

def req (R : ER.Edges n) (i : Label n b) := inside i.val \ R

def avoid (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :=
  oddsProbability (ER.pairs n) (fun e => exp (-t e))
    (cubeAvoid (req (E ∪ Zigzag.holes Y)) (pending Y))

def drift (t : EdgeField n) (X : Graph n) :=
  exp (-(∑ e ∈ ER.pairs n, t e)/2) * exp (∑ e ∈ X.val, t e)

theorem drift_pos (t : EdgeField n) (X : Graph n) : 0 < drift t X := by
  unfold drift
  positivity

theorem drift_mono {t : EdgeField n} (nn : ∀ e, 0 ≤ t e) (X Z : Graph n) (sub : X.val ⊆ Z.val) :
    drift t X ≤ drift t Z :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => nn _)) (exp_pos _).le

theorem drift_mul (t u : EdgeField n) (X : Graph n) :
    drift t X * drift u X = drift (fun e => t e + u e) X := by
  unfold drift
  simp only [sum_add_distrib,← exp_add]
  congr 1
  ring

theorem seen_iff (Y : Finset (Label n b)) (E : ER.Edges n) (X : Graph n) :
    seen X b = Y ∧ Disjoint X.val E ↔
      Disjoint X.val (E ∪ Zigzag.holes Y) ∧
      cubeAvoid (req (E ∪ Zigzag.holes Y)) (pending Y)
        ((ER.pairs n \ (E ∪ Zigzag.holes Y)) \ X.val) := by
  constructor
  · rintro ⟨hy,he⟩
    have hd := disjoint_union_right.mpr ⟨he,(alive _ _).mp hy.ge⟩
    refine ⟨hd,fun i hi h => (mem_sdiff.mp hi).2 ?_⟩
    rw [← hy]
    apply mem_filter.mpr
    refine ⟨mem_univ _,disjoint_left.mpr fun e hx he => ?_⟩
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨he,disjoint_left.mp hd hx⟩))).2 hx
  rintro ⟨hd,h⟩
  obtain ⟨he,hh⟩ := disjoint_union_right.mp hd
  refine ⟨Subset.antisymm ?_ ((alive _ _).mpr hh),he⟩
  intro i hi
  by_contra hy
  have hx : Disjoint X.val (inside i.val) := (mem_filter.mp hi).2
  apply h i (mem_sdiff.mpr ⟨mem_univ _,hy⟩)
  intro e he
  obtain ⟨hs,hr⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inside_subset _ hs,hr⟩,disjoint_left.mp hx.symm hs⟩

theorem complement (B : ER.Edges n) (t : EdgeField n) (P : ER.Edges n → Prop) :
    (∑ S ∈ B.powerset, if P (B \ S) then exp (∑ e ∈ S, t e) else 0) =
      (∏ e ∈ B, (1 + exp (t e))) *
        oddsProbability B (fun e => exp (-t e)) P := by
  have id1 : (∏ e ∈ B, (1 + exp (t e))) =
      exp (∑ e ∈ B, t e) * oddsNormaliser B (fun e => exp (-t e)) := by
    rw [exp_sum,oddsNormaliser,← prod_mul_distrib]
    exact prod_congr rfl fun e _ => by
      rw [mul_add,mul_one,← exp_add,add_neg_cancel,exp_zero,add_comm]
  have pos : 0 < oddsNormaliser B (fun e => exp (-t e)) :=
    prod_pos fun _ _ => by positivity
  rw [id1,oddsProbability,mul_assoc,mul_div_cancel₀ _ pos.ne',oddsSum,mul_sum]
  apply sum_bij (fun S _ => B \ S)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · intro S hS T hT h
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS),Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)]
      using congrArg (fun U => B \ U) h
  · exact fun S hS => ⟨B \ S,mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)⟩
  intro S hS
  by_cases hp : P (B \ S)
  · rw [ite_eq_left hp,ite_eq_left hp,mul_one,← exp_sum,← exp_add,sum_neg_distrib,
      ← sum_sdiff (f := t) (mem_powerset.mp hS)]
    congr 1
    ring
  rw [ite_eq_right hp,ite_eq_right hp,mul_zero,mul_zero]

theorem avoid_eq (Y : Finset (Label n b)) (hE : E ⊆ ER.pairs n) (t : EdgeField n) :
    avoid Y E t = oddsProbability (ER.pairs n \ (E ∪ Zigzag.holes Y))
      (fun e => exp (-t e)) (cubeAvoid (req (E ∪ Zigzag.holes Y)) (pending Y)) := by
  rw [← oddsProbability_sdiff _ _ _ _ (union_subset hE (holes_pairs Y)) (fun e => (exp_pos _).le)]
  apply oddsProbability_congr
  intro S _
  exact ⟨fun h i hi sub => h i hi (sub.trans sdiff_subset),fun h i hi sub =>
    h i hi (fun e he => mem_sdiff.mpr ⟨sub he,(mem_sdiff.mp he).2⟩)⟩

theorem norm_eq (Y : Finset (Label n b)) (hE : E ⊆ ER.pairs n) (t : EdgeField n) :
    norm Y E (drift t) = (Fintype.card (Graph n):ℝ) *
      centeredFieldMass (E ∪ Zigzag.holes Y) t * avoid Y E t := by
  let R := E ∪ Zigzag.holes Y
  let B := ER.pairs n \ R
  let P := cubeAvoid (req R) (pending Y)
  have eq (X : Graph n) : raw Y E (drift t) X = exp (-(∑ e ∈ ER.pairs n, t e)/2) *
      (if Disjoint X.val R then (if P (B \ X.val) then exp (∑ e ∈ X.val, t e) else 0) else 0) := by
    simp only [raw,seen_iff]
    unfold drift
    change (if Disjoint X.val R ∧ P (B \ X.val) then _ else _) = _
    split_ifs <;> simp_all
  have sets : ((ER.pairs n).powerset.filter fun S => Disjoint S R) = B.powerset := by
    ext S
    simp only [mem_filter,mem_powerset,B,subset_sdiff]
  unfold norm
  simp only [eq,← mul_sum]
  rw [graph_sum (fun S => if Disjoint S R then (if P (B \ S) then exp (∑ e ∈ S, t e)
    else 0) else 0),← sum_filter,sets,complement,avoid_eq Y hE,centeredFieldMass,
    mul_div_cancel₀ _ (by positivity : (Fintype.card (Graph n):ℝ) ≠ 0),mul_assoc]
  rfl
#print axioms norm_eq

end Response.Zigzag.Replica.FibreRepair.Transition
end

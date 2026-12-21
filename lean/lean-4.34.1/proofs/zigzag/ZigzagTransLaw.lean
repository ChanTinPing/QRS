module

public import ZigzagRepairNextPlacement
@[expose] public section

/-! A monotone weighted law on the exact observation fibre after forcing
a partition. Restoring free edges preserves both the observation and the
forced absences, so no comparison of conditioning probabilities is needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}

def raw (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) (X : Graph n) :=
  if seen X b = Y ∧ Disjoint X.val E then w X else 0

def norm (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) :=
  ∑ X, raw Y E w X

def law (Y : Finset (Label n b)) (E : ER.Edges n) (w : Graph n → ℝ) (X : Graph n) :=
  raw Y E w X / norm Y E w

theorem raw_nonneg (hw : ∀ X, 0 ≤ w X) (Y : Finset (Label n b)) (E : ER.Edges n) (X : Graph n) :
    0 ≤ raw Y E w X := by unfold raw; split <;> first | exact hw _ | exact le_rfl

theorem norm_nonneg (hw : ∀ X, 0 ≤ w X) (Y : Finset (Label n b)) (E : ER.Edges n) :
    0 ≤ norm Y E w := sum_nonneg fun X _ => raw_nonneg hw _ _ X

theorem law_nonneg (hw : ∀ X, 0 ≤ w X) (Y : Finset (Label n b)) (E : ER.Edges n) (X : Graph n) :
    0 ≤ law Y E w X := div_nonneg (raw_nonneg hw _ _ _) (norm_nonneg hw _ _)

theorem law_total (hn : 0 < norm Y E w) : ∑ X, law Y E w X = 1 := by
  rw [show law Y E w = fun X => raw Y E w X / norm Y E w from rfl,← sum_div]
  exact div_self hn.ne'

theorem law_support (h : law Y E w X ≠ 0) : seen X b = Y ∧ Disjoint X.val E := by
  by_contra hn
  simp [law,raw,hn] at h

theorem restore_le (hw : ∀ X, 0 ≤ w X) (mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z)
    (hd : Disjoint F (E ∪ Zigzag.holes Y)) (X : Graph n) :
    raw Y E w (cleared F X) ≤ raw Y E w X := by
  by_cases h : seen (cleared F X) b = Y ∧ Disjoint (cleared F X).val E
  · have he : Disjoint X.val E := by
      exact disjoint_left.mpr fun e hx he => disjoint_left.mp h.2 (mem_sdiff.mpr
        ⟨hx,fun hf => disjoint_left.mp hd hf (mem_union_left _ he)⟩) he
    rw [raw,ite_eq_left h,raw,ite_eq_left ⟨restore (hd.mono_right subset_union_right) X h.1,he⟩]
    exact mono _ _ sdiff_subset
  rw [raw,ite_eq_right h]
  exact raw_nonneg hw Y E X

theorem absence (hw : ∀ X, 0 ≤ w X) (mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z)
    (Y : Finset (Label n b)) (E : ER.Edges n) (hf : F ⊆ ER.pairs n) :
    (∑ X, law Y E w X * Zigzag.miss F X) ≤ 1 / (2:ℝ)^(F \ (E ∪ Zigzag.holes Y)).card := by
  let D := F \ (E ∪ Zigzag.holes Y)
  have hd : Disjoint D (E ∪ Zigzag.holes Y) := sdiff_disjoint
  have hm : (∑ X, law Y E w (cleared D X)) ≤ 1 := by
    by_cases hn : norm Y E w = 0
    · simp [law,hn]
    rw [← law_total ((norm_nonneg hw _ _).lt_of_ne (Ne.symm hn))]
    exact sum_le_sum fun X _ => div_le_div_of_nonneg_right (restore_le hw mono hd X) (norm_nonneg hw _ _)
  rw [cleared_sum _ (sdiff_subset.trans hf)] at hm
  refine le_trans ?_ ((le_div_iff₀' (by positivity)).mpr hm)
  apply sum_le_sum
  intro X _
  by_cases h : Disjoint X.val F
  · rw [Zigzag.miss,ite_eq_left h,mul_one,ite_eq_left (h.mono_right sdiff_subset)]
  rw [Zigzag.miss,ite_eq_right h,mul_zero]
  split
  · exact law_nonneg hw Y E X
  exact le_rfl

theorem one_hole (hw : ∀ X, 0 ≤ w X) (mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z)
    (Y : Finset (Label n b)) (E : ER.Edges n) (U : Block n)
    (hh : (inside U ∩ Zigzag.holes Y).card ≤ 1) :
    (∑ X, law Y E w X * Zigzag.miss (inside U) X) ≤ 2 / (2:ℝ)^(inside U \ E).card := by
  refine (absence hw mono Y E (inside_subset U)).trans ?_
  have hc := card_sdiff_add_card_inter (inside U \ E) (Zigzag.holes Y)
  have hi := (card_le_card (show (inside U \ E) ∩ Zigzag.holes Y ⊆ inside U ∩ Zigzag.holes Y
    from fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩)).trans hh
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ',show inside U \ (E ∪ Zigzag.holes Y) = (inside U \ E) \ Zigzag.holes Y by ext; simp [not_or,and_assoc]]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms one_hole

end Response.Zigzag.Replica.FibreRepair.Transition
end

module

public import ZigzagRepairNextPair
@[expose] public section

/-! The large-overlap part of a pair sum can discard the truncation
on the first term. Only the second cutoff and the number of shared
internal pairs survive the comparison. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {P Q : Finset (Block n)} {V V' : Block n} {θ β : ℝ}

theorem patchDensity_nonneg (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) (X : Graph n) :
    0 ≤ patchDensity P V b θ β X := by
  rw [patchDensity,patchTerm_eq]
  have h : 0 < singleMass P V b θ β := graphMass_pos _ _ _
  refine div_nonneg ?_ h.le
  split
  · exact (sparseWeight_pos ..).le
  exact le_rfl

theorem patchDensity_mean (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ) :
    finiteMean (patchDensity P V b θ β) = 1 := by
  have h : 0 < singleMass P V b θ β := graphMass_pos _ _ _
  have e := patchTerm_mean P V b θ β
  unfold patchDensity finiteMean
  rw [← sum_div,div_right_comm]
  exact (congrArg (· / singleMass P V b θ β) e).trans (div_self h.ne')

theorem patchDensity_absence (P : Finset (Block n)) (V : Block n) (b : ℕ)
    (ht : 0 ≤ θ) (hp : 0 ≤ β) {F : ER.Edges n} (hF : F ⊆ ER.pairs n) :
    finiteMean (fun X => patchDensity P V b θ β X * Zigzag.miss F X) ≤
      1 / (2:ℝ)^(F \ internal P).card := by
  let w := patchWeight V b θ β
  let p := properBias (internal P) w
  have dom : AbsenceDominated (internal P) p :=
    properBias_dominated _ w (fun _ => (sparseWeight_pos ..).le)
      (fun _ _ sub => sparseWeight_mono V b _ _ ht hp sub)
  have mul (X : Graph n) : patchDensity P V b θ β X * Zigzag.miss F X =
      Fintype.card (Graph n) * (if Disjoint X.val F then p X else 0) := by
    rw [patchDensity_bias]
    unfold Zigzag.miss
    split
    · rw [mul_one]
    rw [mul_zero,mul_zero]
  simp only [finiteMean,mul,← mul_sum,mul_div_cancel_left₀ _ (by positivity : (Fintype.card (Graph n):ℝ) ≠ 0),
    ← sum_filter]
  refine le_trans ?_ (dom.absence (F \ internal P) (sdiff_subset.trans hF)
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2))
  apply sum_le_sum_of_subset_of_nonneg _ (fun X _ _ => dom.nonneg X)
  exact fun X hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.mono_right sdiff_subset⟩

def clipped (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ)
    (keep : Graph n → Prop) (X : Graph n) : ℝ := if keep X then patchDensity P V b θ β X else 0

theorem clipped_nonneg (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ)
    (keep : Graph n → Prop) (X : Graph n) :
    0 ≤ clipped P V b θ β keep X := by
  unfold clipped
  split
  · exact patchDensity_nonneg ..
  exact le_rfl

theorem clipped_le (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β : ℝ)
    (keep : Graph n → Prop) (X : Graph n) :
    clipped P V b θ β keep X ≤ patchDensity P V b θ β X := by
  unfold clipped
  split
  · exact le_rfl
  exact patchDensity_nonneg ..

theorem clipped_sparse (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (θ β : ℝ)
    (A B : Graph n → Prop) :
    finiteMean (fun X => clipped P V b θ β A X * clipped Q V' b θ β B X) ≤
      doubleMass P Q V V' b θ β / (singleMass P V b θ β * singleMass Q V' b θ β) := by
  rw [← patchDensity_joint]
  exact div_le_div_of_nonneg_right (sum_le_sum fun X _ =>
    mul_le_mul (clipped_le ..) (clipped_le ..) (clipped_nonneg ..) (patchDensity_nonneg ..))
    (by positivity)

theorem clipped_large (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ)
    (ht : 0 ≤ θ) (hp : 0 ≤ β) (A B : Graph n → Prop) {C : ℝ} (hc : 0 ≤ C)
    (cap : ∀ X, B X → patchDensity Q V' b θ β X ≤ C * 2^(internal Q).card) :
    finiteMean (fun X => clipped P V b θ β A X * clipped Q V' b θ β B X) ≤
      C * 2^(internal Q ∩ internal P).card := by
  let D := C * 2^(internal Q).card
  have pos : 0 ≤ D := by unfold D; positivity
  have bound (X : Graph n) : clipped Q V' b θ β B X ≤ D * Zigzag.miss (internal Q) X := by
    unfold clipped Zigzag.miss
    by_cases h : Disjoint X.val (internal Q)
    · rw [ite_eq_left h,mul_one]
      split
      · exact cap X (by assumption)
      exact pos
    simp only [ite_eq_right h,patchDensity,patchTerm_eq,zero_div,ite_self,mul_zero,le_refl]
  have step (X : Graph n) : clipped P V b θ β A X * clipped Q V' b θ β B X ≤
      D * (patchDensity P V b θ β X * Zigzag.miss (internal Q) X) := by
    rw [mul_left_comm]
    exact mul_le_mul (clipped_le ..) (bound X) (clipped_nonneg ..) (patchDensity_nonneg ..)
  calc
    _ ≤ D * finiteMean (fun X => patchDensity P V b θ β X * Zigzag.miss (internal Q) X) := by
      unfold finiteMean
      rw [← mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun X _ => step X) (by positivity)
    _ ≤ D * (1 / (2:ℝ)^(internal Q \ internal P).card) :=
      mul_le_mul_of_nonneg_left (patchDensity_absence _ _ _ ht hp (internal_legal Q)) pos
    _ = _ := by
      unfold D
      rw [← card_sdiff_add_card_inter (internal Q) (internal P),pow_add]
      field_simp

#print axioms clipped_sparse
#print axioms clipped_large

end Response.Zigzag.Replica.FibreRepair

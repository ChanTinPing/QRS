module

public import ZigzagTransClip
@[expose] public section

/-! The two pair estimates under the conditional law.
The sparse cost is the exact ratio of the joint and individual partition
masses. The large-overlap bound drops one cutoff, restoring every edge
not already forced absent by the observation or the first partition. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}

variable {P Q : Finset (Block n)} {g m c : ℕ} {D L R : ℝ} {v : Graph n → ℝ}

def ratio (Y : Finset (Label n b)) (E F : ER.Edges n) (w v : Graph n → ℝ) :=
  norm Y (E ∪ F) (fun X => w X * v X) / (norm Y E w * norm Y F v)

theorem law_pair (Y : Finset (Label n b)) (E F : ER.Edges n) (w v : Graph n → ℝ) :
    (∑ X, law Y E w X * law Y F v X) = ratio Y E F w v := by
  unfold law ratio
  simp_rw [div_mul_div_comm]
  rw [← sum_div, norm]
  congr 1
  apply sum_congr rfl
  intro X _
  simp only [raw,disjoint_union_right]
  split_ifs <;> simp_all

theorem sparse (hw : ∀ X, 0 ≤ w X) (hv : ∀ X, 0 ≤ v X) :
    (∑ X, clipped Y P c g m D L w X * clipped Y Q c g m D R v X) ≤
      ratio Y (internal P) (internal Q) w v := by
  rw [← law_pair]
  exact sum_le_sum fun X _ =>
    mul_le_mul (clip_le hw) (clip_le hv) (clip_nn hv) (law_nonneg hw _ _ X)

def unshared (Y : Finset (Label n b)) (E F : ER.Edges n) :=
  (F \ (E ∪ Zigzag.holes Y)).card

def largeCost (Y : Finset (Label n b)) (E F : ER.Edges n) (v : Graph n → ℝ) (R : ℝ) :=
  R / norm Y F v / (2:ℝ)^unshared Y E F

theorem clip_cap (hv : ∀ X, 0 ≤ v X) (hr : 0 ≤ R) :
    clipped Y Q c g m D R v X ≤ R / norm Y (internal Q) v * Zigzag.miss (internal Q) X := by
  have h := div_nonneg hr (norm_nonneg hv Y (internal Q))
  by_cases hz : clipped Y Q c g m D R v X = 0
  · rw [hz]
    exact mul_nonneg h (by unfold Zigzag.miss; split <;> norm_num)
  obtain ⟨hh,hy,hq⟩ := clip_mem hz
  rw [clipped,ite_eq_left hh,law,raw,ite_eq_left ⟨hy,hq⟩,Zigzag.miss,ite_eq_left hq,mul_one]
  exact div_le_div_of_nonneg_right hh.2 (norm_nonneg hv _ _)

theorem large (hw : ∀ X, 0 ≤ w X) (mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z)
    (hv : ∀ X, 0 ≤ v X) (hr : 0 ≤ R) :
    (∑ X, clipped Y P c g m D L w X * clipped Y Q c g m D R v X) ≤
      largeCost Y (internal P) (internal Q) v R := by
  have hh := mul_le_mul_of_nonneg_left (absence hw mono Y (internal P) (internal_legal Q))
    (div_nonneg hr (norm_nonneg hv Y (internal Q)))
  rw [mul_one_div] at hh
  refine le_trans ?_ hh
  rw [mul_sum]
  apply sum_le_sum
  intro X _
  rw [mul_left_comm (R / _)]
  exact mul_le_mul (clip_le hw) (clip_cap hv hr) (clip_nn hv) (law_nonneg hw _ _ X)
#print axioms sparse
#print axioms large

end Response.Zigzag.Replica.FibreRepair.Transition
end

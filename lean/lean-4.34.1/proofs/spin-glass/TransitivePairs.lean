module

public import TransitiveAction
public import BlockLoss
@[expose] public section

/-!
# Uniform correlation bounds from the invariant replica law

Only invariance of the two-point function is needed. The two replicas
are independent conditional on the disorder, not unconditionally.
-/

namespace Transitive
open SpinChain MeasureTheory GaussianFloor FiniteField
noncomputable section

variable {L : ℕ}

abbrev Average (L : ℕ) := (Pair L → ℝ) → ℝ

def two (i j : Fin L) (z : Pair L) := site z i * site z j

def four (i j k l : Fin L) (z : Pair L) := two i j z * two k l z

def miss (i j : Fin L) (z : Pair L) : ℝ := if site z i = site z j then 0 else 1

open Classical in
def localMiss (i : Fin L) (T : Finset (Fin L)) (z : Pair L) : ℝ :=
  if ∀ j ∈ T, site z i = site z j then 0 else 1

def disorderSquare {I : Type} [Fintype I] (p : (I → ℝ) → Spin L → ℝ)
    (f : Spin L → ℝ) : ℝ :=
  ∫ g, (∑ x, p g x * f x)^2 ∂std I

theorem squared (w : Spin L → ℝ) (f : Spin L → ℝ) :
    (∑ x, w x * f x)^2 = pair w (fun z => f z.1 * f z.2) := by
  rw [sq, Finset.sum_mul]
  unfold pair Covariance.mean Covariance.base
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem two_point (w : Spin L → ℝ) (i j : Fin L) :
    (∑ x, w x * bond x (i,j))^2 = pair w (two i j) := by
  rw [squared]
  congr 1
  ext z
  unfold two site bond
  ring

theorem four_point (w : Spin L → ℝ) (i j k l : Fin L) :
    (∑ x, w x * (bond x (i,j) * bond x (k,l)))^2 = pair w (four i j k l) := by
  rw [squared]
  congr 1
  ext z
  unfold four two site bond
  ring

theorem overlap_mean (z : Pair L) :
    overlap z = (∑ i : Fin L, site z i) / (L : ℝ) := by
  rw [overlap, ChainOrder.meanOn, Fin.sum_univ_eq_sum_range, zero_add, Nat.Ico_zero_eq_range]

theorem mismatch (i j : Fin L) (z : Pair L) :
    1 - two i j z = 2 * miss i j z := by
  have ha (i : Fin L) : site z i = 1 ∨ site z i = -1 := by
    rcases le_total (site z i) 0 with h|h
    · right; linarith [abs_of_nonpos h, abs_site z i]
    · left; rw [← abs_of_nonneg h, abs_site]
  unfold two miss
  rcases ha i with hi|hi <;> rcases ha j with hj|hj <;> norm_num [hi, hj]

private theorem union (i : Fin L) (T : Finset (Fin L)) (z : Pair L) :
    localMiss i T z ≤ ∑ j ∈ T, miss i j z := by
  have hn (j : Fin L) : 0 ≤ miss i j z := by unfold miss; split <;> norm_num
  unfold localMiss
  split
  · exact Finset.sum_nonneg fun j _ => hn j
  · rename_i h
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    exact (by simp [miss,hne] : (1:ℝ) ≤ miss i j z).trans
      (Finset.single_le_sum (f := fun k => miss i k z) (fun k _ => hn k) hj)

structure Estimates (E : Average L) : Prop where
  gap (i j : Fin L) : 1 - E (two i j) = 2 * E (miss i j)
  triangle (i j k : Fin L) :
    1 - E (two i j) ≤ (1 - E (two i k)) + (1 - E (two j k))
  row (i : Fin L) :
    (∑ j, E (two i j)) / (L : ℝ) = E (fun z => overlap z ^ 2)
  every (i j : Fin L) : 1 - E (two i j) ≤ 2 * (1 - E (fun z => overlap z ^ 2))
  quadruple (i j k l : Fin L) :
    1 - E (four i j k l) ≤ 4 * (1 - E (fun z => overlap z ^ 2))
  localSet (i : Fin L) (T : Finset (Fin L)) :
    E (localMiss i T) ≤ (T.card : ℝ) * (1 - E (fun z => overlap z ^ 2))

theorem estimates {E : Average L} (c : Edge L → ℝ)
    (hE : ∀ f, E f = annealed (fun _ => 1) bond c f)
    (hs : ∀ i j : Fin L, ∃ π : Equiv.Perm (Fin L), π i = j ∧
      ∀ f, E f = E (fun z => f (replicas π z))) : Estimates E := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  have hn : ∑ _ : Spin L, (1 : ℝ) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
  obtain ⟨ν,hν,hrep⟩ := replica_law (fun _ => zero_le_one) hn bond c
  have law (f : Pair L → ℝ) : (∫ z, f z ∂ν) = E f := (hrep f).trans (hE f).symm
  have avg (f : Fin L → Pair L → ℝ) :
      E (fun z => (∑ i, f i z) / (L:ℝ)) = (∑ i, E (f i)) / (L:ℝ) := by
    rw [← law, integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp only [law]
  have gap (i j : Fin L) : 1 - E (two i j) = 2 * E (miss i j) := by
    have h := integral_congr_ae (ae_of_all ν (mismatch i j))
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul, law, law] at h
    exact h
  have tri (i j k : Fin L) :
      1 - E (two i j) ≤ (1 - E (two i k)) + (1 - E (two j k)) := by
    have h := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite
      (fun z => BlockLoss.sign_triangle (abs_site z i).le (abs_site z j).le (abs_site z k).le)
    rw [integral_add Integrable.of_finite Integrable.of_finite] at h
    simp only [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul] at h
    rw [← law, ← law, ← law]
    exact h
  let R (i : Fin L) := (∑ j, E (two i j)) / (L:ℝ)
  have rows (i j : Fin L) : R i = R j := by
    obtain ⟨π,hπ,h⟩ := hs i j
    unfold R
    conv_rhs => rw [← Equiv.sum_comp π]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h (two i k)]
    simp only [two, site_map, hπ]
    rfl
  let Q := E (fun z => overlap z ^ 2)
  have row (i : Fin L) : R i = Q := by
    have hl : (L:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    have he (z : Pair L) :
        overlap z ^ 2 = (∑ i : Fin L, (∑ j, two i j z) / (L:ℝ)) / (L:ℝ) := by
      simp only [overlap_mean, two, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
      ring
    unfold Q
    simp only [he]
    rw [avg (fun i z => (∑ j, two i j z) / (L:ℝ))]
    simp only [fun k => avg (two k)]
    change R i = (∑ j, R j) / (L:ℝ)
    simp only [fun j => rows j i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have every (i j : Fin L) : 1 - E (two i j) ≤ 2 * (1-Q) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => tri i j k)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hl : (0:ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hr (i : Fin L) : ∑ j, E (two i j) = Q * L := (div_eq_iff hl.ne').mp (row i)
    apply le_of_mul_le_mul_left _ hl
    linarith [hr i, hr j]
  refine ⟨gap, tri, row, every, ?_, ?_⟩
  · intro i j k l
    have hb (z : Pair L) (a b : Fin L) : |two a b z| ≤ 1 := by simp [two, abs_mul, abs_site]
    have h := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite
      (fun z => BlockLoss.sign_triangle (hb z i j) (hb z k l) (by norm_num : |(1:ℝ)| ≤ 1))
    simp only [mul_one] at h
    rw [integral_add Integrable.of_finite Integrable.of_finite] at h
    simp only [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul] at h
    change 1 - (∫ z, four i j k l z ∂ν) ≤ _ at h
    rw [law, law, law] at h
    change 1 - E (four i j k l) ≤ 4 * (1-Q)
    linarith [every i j, every k l]
  · intro i T
    have h := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite (union i T)
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), law] at h
    simp only [law] at h
    refine h.trans ((Finset.sum_le_sum (g := fun _ => 1-Q) ?_).trans_eq ?_)
    · intro j _; linarith [gap i j, every i j]
    · rw [Finset.sum_const, nsmul_eq_mul]

end
end Transitive

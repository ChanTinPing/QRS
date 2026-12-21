module

public import HEAGaussian
public import FinitePositivity
@[expose] public section

/-!
# Gaussian rectangles at a specified dyadic level

We extract just the variance from the parent level. The other occurrences
of all crossing edges remain in the random prior.
-/

namespace HEA
open MeasureTheory Real SpinChain GaussianFloor FiniteField ChainOrder
noncomputable section

variable {n k a u b v s : ℕ} {β σ : ℝ}

private def mask (a u t : ℕ) : ℝ := if t ∈ Finset.Ico a (a+u) then 1 else 0

private def signal (β σ : ℝ) (k a u b v : ℕ) (e : Edge (size n)) : ℝ :=
  step β σ k * mask a u e.1 * mask b v e.2

private theorem quotient (hs : size k ∣ s) {i : ℕ} (hi : s ≤ i) (hi' : i < s+size k) :
    i / size k = s / size k := by
  have hn := size_pos k
  apply Nat.le_antisymm _ (Nat.div_le_div_right hi)
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hn, Nat.succ_mul, Nat.div_mul_cancel hs]
  exact hi'

private theorem fits (hk : 0 < k) (hkn : k ≤ n) (hs : size k ∣ s)
    (ha : s ≤ a) (hab : a+u ≤ b) (hb : b+v ≤ s + size k)
    (e : Edge (size n)) : signal β σ k a u b v e ^ 2 ≤ amp β σ e ^ 2 := by
  by_cases hi : e.1.val ∈ Finset.Ico a (a+u)
  · by_cases hj : e.2.val ∈ Finset.Ico b (b+v)
    · obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hj
      have hl : e.1 < e.2 := show e.1.val < e.2.val by omega
      have hd : e.1.val / size k = e.2.val / size k :=
        (quotient hs (ha.trans h₁) (by omega)).trans
          (quotient hs (by omega : s ≤ e.2.val) (by omega)).symm
      let t : Fin n := ⟨k-1,by omega⟩
      rw [amp_sq]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun r => layer β σ e r ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
      simp only [signal,mask,ite_eq_left hi,ite_eq_left hj,mul_one,layer,
        show t.val+1=k by unfold t; simp; omega, ite_eq_left (And.intro hl hd)]
    · simp [signal,mask,hj,sq_nonneg]
  · simp [signal,mask,hi,sq_nonneg]

private theorem scaled (hu : 0 < u) (hv : 0 < v) (x : Spin (size n)) (e : Edge (size n)) :
    signal β σ k a u b v e * bond x e =
      step β σ k * √((u : ℝ) * v) * tensor a u b v x e := by
  change signal β σ k a u b v e * bond x e =
    step β σ k * √((u : ℝ) * v) * (mask a u e.1 * mask b v e.2 * bond x e / √((u : ℝ) * v))
  unfold signal
  field_simp

theorem rectangle (hk : 0 < k) (hkn : k ≤ n) (hs : size k ∣ s)
    (hend : s + size k ≤ size n) (hu : 0 < u) (hv : 0 < v)
    (ha : s ≤ a) (hab : a+u ≤ b) (hb : b+v ≤ s + size k) (hβ : 0 < β) (σ : ℝ) :
    expect β σ n
      (fun z => BlockLoss.neg (meanOn (site z) a u * meanOn (site z) b v)) ≤
      Scales.D (step β σ k * √((u:ℝ) * v)) := by
  have hh : a+u ≤ size n := by omega
  have hh' : b+v ≤ size n := by omega
  have hq : (fun z : Spin (size n) × Spin (size n) =>
      BlockLoss.neg (meanOn (site z) a u * meanOn (site z) b v)) =
      negQ (tensor a u b v) := by
    funext z
    rw [BlockLoss.neg,negQ,tensor_q hh hh',max_comm]
  rw [reduction,hq]
  refine GaussianFloor.extract LocalField.positive (fun _ => zero_le_one)
    (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
    (fits hk hkn hs ha hab hb) (scaled hu hv)
    (fun x => (tensor_norm hu hv hh hh' x).le) ?_
  have hx := size_pos k
  unfold step
  positivity

theorem factor {l : ℕ} (hl : l ≤ k) : size (k-l) * size l = size k := by
  unfold size
  rw [← pow_add,Nat.sub_add_cancel hl]

theorem power (k : ℕ) (d : ℝ) : (size k:ℝ)^d = (2:ℝ)^((k:ℝ)*d) := by
  simp only [size,Nat.cast_pow,Nat.cast_ofNat,rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem choose {d : ℝ} (hd : 0 < d) (hu : d < 1) (hk : 0 < k) :
    ∃ l : ℕ, l < k ∧ (size l:ℝ) ≤ (size k:ℝ)^(1-d) ∧
      (size k:ℝ)^(1-d) / 2 ≤ size l := by
  let l := ⌊(k:ℝ)*(1-d)⌋₊
  have hl : (l:ℝ) ≤ (k:ℝ)*(1-d) := Nat.floor_le (by positivity)
  have hl' : (k:ℝ)*(1-d) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hlt : (l:ℝ) < k := by nlinarith [show (0:ℝ) < k by positivity]
  refine ⟨l,by exact_mod_cast hlt,?_,?_⟩
  · rw [power]
    convert! Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl using 1
    simp [size]
  · rw [power, div_le_iff₀ (by norm_num)]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl'.le) ?_
    simp [Real.rpow_add (by norm_num : (0:ℝ)<2),size]

theorem strength {d : ℝ} (hβ : 0 < β) (hσ : 2*d = 1-σ)
    {l : ℕ} (hl : (size k:ℝ)^(1-d) / 2 ≤ size l) :
    (2*β)/4 * (size k:ℝ)^d ≤ step β σ k * √((size l:ℝ) * size l) := by
  have hk := size_pos k
  have hkp : 0 < (size k:ℝ) := by positivity
  rw [step, ← sq, sqrt_sq (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  have he : (size k:ℝ)^(-σ) * (size k:ℝ)^(1-d) = (size k:ℝ)^d := by
    rw [← Real.rpow_add hkp, show -σ+(1-d)=d by linarith]
  rw [← he]
  exact le_of_eq (by ring)

end
end HEA

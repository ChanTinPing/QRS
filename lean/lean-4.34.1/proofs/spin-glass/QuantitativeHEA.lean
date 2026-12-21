module

public import HEALoss
public import HEAHigh
public import QuantitativeChainScale
@[expose] public section

/-! # Hierarchical bounds with explicit scales and temperature threshold -/

namespace QuantitativeHEA
open HEA MeasureTheory Real SpinChain ChainOrder QuantitativeChain
noncomputable section

variable {n k s : ℕ} {β σ : ℝ}

/-- The same summable series as on a line, evaluated at twice the inverse temperature. -/
theorem series_bound (hs : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (n : ℕ) :
    1 - expect β σ n (fun z => |overlap z|) ≤ series (2*β) σ := by
  let : MeasurableSpace (Spin (size n)) := ⊤
  let : MeasurableSingletonClass (Spin (size n)) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hν,H⟩ := distribution β σ n
  have hd : 0 < delta σ := by unfold delta; linarith
  have hd' : delta σ < 1 := by unfold delta; linarith
  have hc : 2*delta σ = 1-σ := by unfold delta; ring
  obtain ⟨m,N,hsize,hstep,_,hcost⟩ := HEA.path H hc hd hd' hb (le_refl n) (dvd_zero _)
    (by omega : 0 + size n ≤ size n)
  have hρ : 0 < ratio σ := by unfold ratio; linarith
  have hρ' : ratio σ < 1 := by unfold ratio; linarith
  have hj (j) (hj : j + 1 < m) : (N j:ℝ) ≤ (N (j+1):ℝ)^(ratio σ) := by
    refine (hstep j hj).trans (rpow_le_rpow_of_exponent_le ?_ ?_)
    · exact_mod_cast (show 1 ≤ N (j+1) by have := hsize _ hj; omega)
    · unfold ratio; linarith
  have htot := hcost.trans (QuantitativeChain.path (by positivity : 0 < 2*β)
    hd hρ hρ' hsize hj)
  change (∫ z, 1 - |overlap z| ∂ν) ≤ _ at htot
  rw [integral_sub (integrable_const _) Integrable.of_finite, H (fun z => |overlap z|),
    integral_const, probReal_univ, one_smul] at htot
  exact htot

theorem loss_bound (hs : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (n : ℕ) :
    ∑ k ∈ Finset.range n, expect β σ n (barLoss n k) ≤ series (2*β) σ := by
  rw [sum_expected]
  exact series_bound hs hu hb n

theorem geometric (hs : 1/2 < σ) (hu : σ < 1) (hb : 0 < β)
    (hB : 32 ≤ log (2*β/4)) (n : ℕ) :
    ∑ k ∈ Finset.range n, expect β σ n (barLoss n k) ≤
      √50 * (log (2*β/4)*delta σ*log 2)^(-(1/8:ℝ)) / (1 - (ratio σ)^(1/8:ℝ)) :=
  (loss_bound hs hu hb n).trans (majorant (by positivity) hB (by linarith) hu)

theorem variance (hs : 1/2 < σ) (β : ℝ) (i : Fin (size n)) :
    ∑ j, Hot.weight (amp β σ) i j ≤ β^2 / (1 - (2:ℝ)^(1-2*σ)) := by
  let r := (2:ℝ)^(1-2*σ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine (row_bound β σ i).trans ?_
  apply (Finset.sum_le_sum (fun k _ => step_bound β σ (k.val+1))).trans
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r^(k+1))]
  have hg := summable_geometric_of_lt_one hr.le hr'
  have hh : ∑ k ∈ Finset.range n, r^(k+1) ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hr']
    refine le_trans ?_ (hg.sum_le_tsum (Finset.range n) fun _ _ => by positivity)
    exact Finset.sum_le_sum fun k _ => pow_le_pow_of_le_one hr.le hr'.le (by omega)
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg β)).trans_eq (div_eq_mul_inv _ _).symm

theorem high_temperature (hs : 1/2 < σ) (hb : |β| ≤ √((1 - (2:ℝ)^(1-2*σ))/32))
    (n : ℕ) :
    expect β σ n (fun z => overlap z ^ 2) ≤ 2 / (2:ℝ)^n := by
  have hr : (2:ℝ)^(1-2*σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [reduction, show (2:ℝ)^n = (size n:ℝ) by simp [size]]
  apply Hot.graph _ (size_pos n)
  intro i
  refine (variance hs β i).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hh := pow_le_pow_left₀ (abs_nonneg β) hb 2
  rw [sq_abs, sq_sqrt (by positivity)] at hh
  linarith

/-- A single jump at a specified aligned block, keeping the full average
over all the dyadic descendants of the rounded level. -/
theorem descendant_average {d : ℝ} (hc : 2*d = 1-σ) (hd : 0 < d) (hu : d < 1)
    (hβ : 0 < β) (hk : 0 < k) (hkn : k ≤ n) (hs : size k ∣ s)
    (hend : s + size k ≤ size n) :
    let l := ⌊(k:ℝ)*(1-d)⌋₊
    let b := size (k-l)
    let gap := fun u v => 1 - HEA.expect β σ n (fun z => |meanOn (site z) u v|)
    gap s (size k) ≤ (∑ i : Fin b, gap (s+i.val*size l) (size l)) / b +
      √(2 * Scales.D (2*β/4 * (size k:ℝ)^d)) := by
  intro l
  have hl : l < k := by
    have hle : (l:ℝ) ≤ (k:ℝ)*(1-d) := Nat.floor_le (by positivity)
    exact_mod_cast (show (l:ℝ) < k by nlinarith [show (0:ℝ) < k by positivity])
  have hlarge : (size k:ℝ)^(1-d) / 2 ≤ size l := by
    have he : (k:ℝ)*(1-d) < (l:ℝ)+1 := Nat.lt_floor_add_one _
    rw [power, div_le_iff₀ (by norm_num)]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he.le) ?_
    simp [Real.rpow_add (by norm_num : (0:ℝ)<2),size]
  let : MeasurableSpace (Spin (size n)) := ⊤
  let : MeasurableSingletonClass (Spin (size n)) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hν,H⟩ := distribution β σ n
  let b := size (k-l)
  have hb : 0 < b := size_pos _
  let a := fun i : Fin b => s + off (size k) b i
  let q := fun z : Replicas n => fun i : Fin b => meanOn (site z) (a i) (size l)
  have ha (i : Fin b) : a i + size l ≤ s + size k := by
    have h := inside s (size k) b i
    unfold b at h
    rw [len_eq hl.le] at h
    exact h
  have hq (z : Replicas n) (i : Fin b) : |q z i| ≤ 1 :=
    mean_bound (X := site) (fun z t _ => abs_site z t)
      ((ha i).trans hend) (size_pos _) z
  have ho (i j : Fin b) (hij : i < j) :
      (∫ z, BlockLoss.neg (q z i * q z j) ∂ν) ≤
        Scales.D (2*β/4 * (size k:ℝ)^d) := by
    have h := consecutive s (size k) b (show i.val < j.val from hij)
    unfold b at h
    rw [len_eq hl.le] at h
    rw [H]
    have hk' := size_pos k
    refine le_trans ?_ (Scales.D_antitone (by positivity) (strength hβ hc hlarge))
    exact rectangle hk hkn hs hend (size_pos _) (size_pos _) (Nat.le_add_right s _)
      h (ha j) hβ σ
  have hall (i j : Fin b) (h : i ≠ j) :
      (∫ z, BlockLoss.neg (q z i * q z j) ∂ν) ≤
        Scales.D (2*β/4 * (size k:ℝ)^d) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ho i j h
    · simp only [mul_comm (q _ i)]
      exact ho j i h
  have hw (z : Replicas n) : BlockLoss.avg (wt (size k) b) (q z) = meanOn (site z) s (size k) := by
    have h := weighted_mean (site z) s (size k) hb (size_le (Nat.sub_le k l))
    unfold b at h
    simp only [len_eq hl.le] at h
    exact h
  have hcost := BlockLoss.expected_loss (w := wt (size k) b)
    (fun i => by unfold wt; positivity) (weights (size_pos _) hb) (q := q)
    (fun _ => measurable_of_countable _) hq (D_nonneg _) (fun i j hij _ _ => hall i j hij)
  have he (i : Fin b) : wt (size k) b i = (b:ℝ)⁻¹ := by
    have hb' : 0 < (b:ℝ) := by positivity
    have hl' : 0 < (size l:ℝ) := by exact_mod_cast size_pos _
    have hmul : (size k:ℝ) = (b:ℝ)*size l := by exact_mod_cast (factor hl.le).symm
    unfold wt
    rw [hmul, show len (size k) b i = size l from len_eq hl.le i]
    field_simp
  have ha' (i : Fin b) : a i = s + i.val * size l := by
    unfold a b
    rw [off_eq hl.le]
  simp only [BlockLoss.loss, hw, BlockLoss.mag, he] at hcost
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hcost
  simp only [integral_const_mul, ← Finset.mul_sum] at hcost
  simp only [H, q, ha', b] at hcost
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [sub_div, div_self (show (b:ℝ) ≠ 0 by positivity), div_eq_inv_mul]
  linarith

end
end QuantitativeHEA

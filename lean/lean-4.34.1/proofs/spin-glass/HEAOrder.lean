module

public import HEARectangle
@[expose] public section

/-!
# Jumping to equally sized dyadic descendants

The cut size is chosen anew at each parent. One descendant, chosen by
expectation, pays for the parent's deficit up to the rectangle error.
Reading the resulting finite path upward permits the common series bound.
-/

namespace HEA
open MeasureTheory Real SpinChain GaussianFloor FiniteField ChainOrder Filter
open scoped Topology
noncomputable section

variable {n k l s : ℕ} {β σ d : ℝ}

theorem off_eq (hl : l ≤ k) (i : ℕ) :
    off (size k) (size (k-l)) i = i * size l := by
  have hd : size (k-l) ∣ size k := ⟨size l,(factor hl).symm⟩
  rw [off, Nat.mod_eq_zero_of_dvd hd, Nat.min_zero, add_zero]
  have hh : size k / size (k-l) = size l := by
    calc
      _ = (size (k-l) * size l) / size (k-l) := by rw [factor hl]
      _ = _ := Nat.mul_div_cancel_left _ (size_pos _)
  rw [hh]

theorem len_eq (hl : l ≤ k) (i : ℕ) :
    len (size k) (size (k-l)) i = size l := by
  rw [len, off_eq hl, off_eq hl, Nat.succ_mul]
  omega

theorem size_le (hl : l ≤ k) : size l ≤ size k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hl

abbrev Replicas (n : ℕ) := Spin (size n) × Spin (size n)

private theorem costs_nn (v : ℝ) : 0 ≤ Scales.D v := by
  unfold Scales.D
  split
  · exact zero_le_one
  · rename_i h
    have h₁ : 0 < log v := by linarith
    have h₂ := log_nonneg (show 1 ≤ log v by linarith)
    exact le_min zero_le_one (by positivity)

section law

variable [MeasurableSpace (Replicas n)] [MeasurableSingletonClass (Replicas n)]
  {ν : Measure (Replicas n)} [IsProbabilityMeasure ν]

private theorem descend (H : ∀ f : Replicas n → ℝ, (∫ w, f w ∂ν) = expect β σ n f)
    (hc : 2*d = 1-σ) (hd : 0 < d) (hu : d < 1) (hβ : 0 < β)
    (hk : 0 < k) (hkn : k ≤ n) (hs : size k ∣ s) (hend : s + size k ≤ size n) :
    ∃ a l : ℕ, l < k ∧ size l ∣ a ∧ a + size l ≤ size n ∧
      (size l:ℝ) ≤ (size k:ℝ)^(1-d) ∧
      deficit ν site s (size k) ≤ deficit ν site a (size l) +
        √(2 * Scales.D (2*β/4 * (size k:ℝ)^d)) := by
  obtain ⟨l,hl,hsmall,hlarge⟩ := choose hd hu hk
  let b := size (k-l)
  have hb : 0 < b := size_pos _
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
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
  obtain ⟨i,hi⟩ := worst_child (w := wt (size k) b) (fun t => by unfold wt; positivity)
    (weights (size_pos _) hb) (q := q) (fun _ => measurable_of_countable _) hq
    (costs_nn _) hall
  have hw (z : Replicas n) : BlockLoss.avg (wt (size k) b) (q z) = meanOn (site z) s (size k) := by
    have h := weighted_mean (site z) s (size k) hb (size_le (Nat.sub_le k l))
    unfold b at h
    simp only [len_eq hl.le] at h
    exact h
  simp only [hw] at hi
  refine ⟨a i,l,hl,?_,(ha i).trans hend,hsmall,hi⟩
  have hv : size l ∣ size k := ⟨b,by rw [mul_comm]; exact (factor hl.le).symm⟩
  unfold a b
  rw [off_eq hl.le]
  exact dvd_add (hv.trans hs) (dvd_mul_left _ _)

theorem path (H : ∀ f : Replicas n → ℝ, (∫ w, f w ∂ν) = expect β σ n f)
    (hc : 2*d = 1-σ) (hd : 0 < d) (hu : d < 1) (hβ : 0 < β)
    (hkn : k ≤ n) (hs : size k ∣ s) (hend : s + size k ≤ size n) :
    ∃ (m : ℕ) (N : ℕ → ℕ), (∀ j < m, 2 ≤ N j) ∧
      (∀ j, j + 1 < m → (N j:ℝ) ≤ (N (j+1):ℝ)^(1-d)) ∧
      (∀ j, j + 1 = m → N j = size k) ∧
      deficit ν site s (size k) ≤ ∑ j ∈ Finset.range m,
        √(2 * Scales.D (2*β/4 * (N j:ℝ)^d)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases h : k = 0
    · subst k
      refine ⟨0,fun _ => 0,by simp,by simp,by simp,?_⟩
      have hh (z : Replicas n) : |site z s| = 1 := abs_site _ _
      change deficit ν site s 1 ≤ _
      simp [deficit, meanOn, Nat.Ico_succ_singleton, hh]
    obtain ⟨a,l,hl,ha,he,hsmall,hcost⟩ :=
      descend H hc hd hu hβ (Nat.pos_of_ne_zero h) hkn hs hend
    obtain ⟨m,N,hsize,hstep,htop,hchild⟩ := ih l hl (hl.le.trans hkn) ha he
    let M (j : ℕ) := if j < m then N j else size k
    have hold (j : ℕ) (hj : j < m) : M j = N j := ite_eq_left hj
    have hnew : M m = size k := ite_eq_right (lt_irrefl m)
    refine ⟨m+1,M,?_,?_,?_,?_⟩
    · intro j hj
      by_cases hjm : j < m
      · rw [hold j hjm]; exact hsize j hjm
      · rw [show j = m by omega,hnew]
        exact size_le (show 1 ≤ k by omega)
    · intro j hj
      rw [hold j (by omega)]
      by_cases hjm : j + 1 < m
      · rw [hold (j+1) hjm]; exact hstep j hjm
      · have heq : j+1 = m := by omega
        rw [heq,hnew,htop j heq]
        exact hsmall
    · intro j hj
      rw [show j=m by omega,hnew]
    · rw [Finset.sum_range_succ,hnew]
      refine hcost.trans (add_le_add ?_ le_rfl)
      exact hchild.trans_eq (Finset.sum_congr rfl fun j hj => by
        rw [hold j (Finset.mem_range.mp hj)])

end law

theorem distribution (β σ : ℝ) (n : ℕ)
    [MeasurableSpace (Spin (size n))] [MeasurableSingletonClass (Spin (size n))] :
    ∃ ν : Measure (Replicas n), IsProbabilityMeasure ν ∧
      ∀ f, (∫ w, f w ∂ν) = expect β σ n f := by
  have h : ∑ _ : Spin (size n), (1 : ℝ) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
  obtain ⟨ν,hν,H⟩ := replica_law (fun _ => zero_le_one) h bond (amp β σ)
  exact ⟨ν,hν,fun f => (H f).trans (reduction β σ _).symm⟩

theorem quantitative (hc : 2*d = 1-σ) (hd : 0 < d) (hu : d < 1)
    (hβ : 0 < β) (hB : 32 ≤ log (2*β/4)) (n : ℕ) :
    1 - expect β σ n (fun z => |overlap z|) ≤ Scales.bound (2*β) d (1-d) ∧
    expect β σ n (fun z => |overlap z|) ≤ 1 ∧
    1 - 2*Scales.bound (2*β) d (1-d) ≤ expect β σ n (fun z => overlap z ^ 2) ∧
    expect β σ n (fun z => overlap z ^ 2) ≤ 1 := by
  let : MeasurableSpace (Spin (size n)) := ⊤
  let : MeasurableSingletonClass (Spin (size n)) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hν,H⟩ := distribution β σ n
  obtain ⟨m,N,hsize,hstep,_,hcost⟩ := path H hc hd hu hβ (le_refl n) (dvd_zero _)
    (by omega : 0 + size n ≤ size n)
  have hρ : 0 < 1-d := by linarith
  have hρ' : 1-d < 1 := by linarith
  have hpath := Scales.path_series (v := fun i => 2*β/4 * (N i:ℝ)^d)
    (by positivity : 0 < 2*β) hB hd hρ hρ' hsize hstep (fun _ _ => le_rfl)
  have hh := hcost.trans (hpath.trans (Scales.series (by positivity) hB hd hρ hρ').2)
  have ha (z : Replicas n) : |overlap z| ≤ 1 :=
    mean_bound (X := site) (fun w i _ => abs_site w i) (by omega : 0+size n ≤ size n) (size_pos _) z
  have hdef : deficit ν site 0 (size n) = 1 - expect β σ n (fun z => |overlap z|) := by
    change (∫ z, 1 - |overlap z| ∂ν) = _
    rw [integral_sub (integrable_const _) Integrable.of_finite, H (fun z => |overlap z|)]
    simp
  have hsq (x : Replicas n) : 1 - 2*(1-|overlap x|) ≤ overlap x ^ 2 := by
    nlinarith [sq_nonneg (1 - |overlap x|),sq_abs (overlap x)]
  have hs := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hsq
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, one_smul, H (fun z => overlap z ^ 2)] at hs
  rw [← hdef]
  refine ⟨hh,?_,(sub_le_sub_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    1).trans hs,?_⟩
  · rw [← H]
    exact (integral_mono (μ := ν) Integrable.of_finite (integrable_const 1) ha).trans (by simp)
  · rw [← H]
    have hi (z : Replicas n) : overlap z ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (ha z)
    exact (integral_mono (μ := ν) Integrable.of_finite (integrable_const 1) hi).trans (by simp)

theorem low_temperature (hσ : 1/2 < σ) (hu : σ < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≥ B, ∀ n,
      1 - expect β σ n (fun z => |overlap z|) < ε ∧
      expect β σ n (fun z => |overlap z|) ≤ 1 ∧
      1 - ε < expect β σ n (fun z => overlap z ^ 2) ∧
      expect β σ n (fun z => overlap z ^ 2) ≤ 1 := by
  let d := (1-σ)/2
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1 := by unfold d; linarith
  have hc : 2*d = 1-σ := by unfold d; ring
  have hm : Tendsto (fun β : ℝ => 2*β) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ht := ((Scales.bound_tendsto hd (1-d)).comp hm).eventually
    (gt_mem_nhds (show 0 < ε/2 by linarith))
  have hl := (tendsto_log_atTop.comp (hm.atTop_div_const
    (by norm_num : (0:ℝ) < 4))).eventually (eventually_ge_atTop 32)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ht.and hl)
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro β hβ n
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hβ
  obtain ⟨ha,hB⟩ := hb β h₁
  change Scales.bound (2*β) d (1-d) < ε/2 at ha
  obtain ⟨hh,hh',hs,hs'⟩ := quantitative hc hd hd' (by linarith : 0 < β) hB n
  exact ⟨by linarith,hh',by linarith,hs'⟩

end
end HEA

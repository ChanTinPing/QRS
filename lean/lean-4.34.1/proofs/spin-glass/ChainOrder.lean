module

public import BlockLoss
public import Scales
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-!
# From a two-interval estimate to uniform order

Sites are natural numbers. The law is any joint law of site replica
products taking values in {-1,1}. Inside [0,L) only the bound for two
disjoint intervals, using the length of their hull, is assumed.

Split each nontrivial interval into consecutive children. Following a
child with largest expected deficit avoids assuming or encoding a tree.
-/

namespace ChainOrder
open MeasureTheory Real Scales BlockLoss
noncomputable section

def off (n b i : ℕ) := i * (n / b) + min i (n % b)

def len (n b i : ℕ) := off n b (i+1) - off n b i

def wt (n b : ℕ) (i : Fin b) : ℝ := (len n b i : ℝ) / n

def meanOn (f : ℕ → ℝ) (s n : ℕ) : ℝ :=
  (∑ t ∈ Finset.Ico s (s+n), f t) / (n : ℝ)

private theorem off_mono {i j : ℕ} (n b : ℕ) (h : i ≤ j) :
    off n b i ≤ off n b j :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min h le_rfl)

private theorem off_last {b : ℕ} (n : ℕ) (hb : 0 < b) : off n b b = n := by
  rw [off, min_eq_right (Nat.mod_lt n hb).le, add_comm, Nat.mod_add_div]

private theorem end_eq (s n b i : ℕ) :
    s + off n b i + len n b i = s + off n b (i+1) := by
  rw [add_assoc, len, Nat.add_sub_of_le (off_mono n b (Nat.le_succ i))]

theorem consecutive {i j : ℕ} (s n b : ℕ) (h : i < j) :
    s + off n b i + len n b i ≤ s + off n b j := by
  rw [end_eq]
  exact Nat.add_le_add_left (off_mono n b h) _

theorem inside (s n b : ℕ) (i : Fin b) :
    s + off n b i + len n b i ≤ s + n := by
  rw [end_eq]
  exact Nat.add_le_add_left ((off_mono n b (show i.val + 1 ≤ b from i.isLt)).trans_eq
    (off_last n (Nat.zero_lt_of_lt i.isLt))) _

theorem is_child (n b i : ℕ) : Child n b (len n b i) := by
  unfold Child len off
  rw [Nat.succ_mul]
  generalize n / b = d
  by_cases h : i < n % b
  · rw [min_eq_left h, min_eq_left h.le]
    exact Or.inr ⟨by omega, by omega⟩
  · rw [min_eq_right (by omega : n % b ≤ i + 1), min_eq_right (by omega : n % b ≤ i)]
    exact Or.inl (by omega)

theorem sum_segments (f : ℕ → ℝ) (s n : ℕ) {b : ℕ} (hb : 0 < b) :
    (∑ i : Fin b, ∑ t ∈ Finset.Ico (s + off n b i) (s + off n b i + len n b i), f t) =
    ∑ t ∈ Finset.Ico s (s+n), f t := by
  let F (j : ℕ) := ∑ t ∈ Finset.range (s + off n b j), f t
  calc
    _ = ∑ i : Fin b, (F (i.val+1) - F i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_Ico_eq_sub _ (by omega : s + off n b i ≤ s + off n b i + len n b i),
        end_eq]
    _ = F b - F 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i), Finset.sum_range_sub]
    _ = _ := by
      rw [Finset.sum_Ico_eq_sub _ (by omega : s ≤ s+n)]
      simp [F, off_last n hb, show off n b 0 = 0 by simp [off]]

theorem weights {n b : ℕ} (hn : 0 < n) (hb : 0 < b) : ∑ i, wt n b i = 1 := by
  have h := sum_segments (fun _ => (1 : ℝ)) 0 n hb
  simp at h
  unfold wt
  rw [← Finset.sum_div, h, div_self (by positivity)]

theorem weighted_mean (f : ℕ → ℝ) (s n : ℕ) {b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    avg (wt n b) (fun i => meanOn f (s + off n b i) (len n b i)) = meanOn f s n := by
  unfold avg meanOn wt
  rw [← sum_segments f s n hb, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlen : 0 < (len n b i : ℝ) := by
    exact_mod_cast (rounded hb hbn (is_child n b i)).1
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ → ℝ} {L s n : ℕ} {β d σ : ℝ}

/-- This is `eq:cross` for the intervals [a,a+u) and [z,z+t). -/
def PairBound (μ : Measure Ω) (X : Ω → ℕ → ℝ) (β σ : ℝ) (L : ℕ) : Prop :=
  ∀ a u z t : ℕ, 0 < u → 0 < t → a + u ≤ z → z + t ≤ L →
    (∫ ω, neg (meanOn (X ω) a u * meanOn (X ω) z t) ∂μ) ≤
      D (β * ((z+t-a : ℕ) : ℝ)^(-σ) * √((u : ℝ) * t))

def deficit (μ : Measure Ω) (X : Ω → ℕ → ℝ) (s n : ℕ) :=
  ∫ ω, 1 - |meanOn (X ω) s n| ∂μ

private theorem measurable_mean (hm : ∀ i < L, Measurable (fun ω => X ω i))
    (hs : s + n ≤ L) : Measurable (fun ω => meanOn (X ω) s n) := by
  unfold meanOn
  refine (Finset.measurable_fun_sum _ (fun t ht => hm t ?_)).div_const _
  exact lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hs

omit [MeasurableSpace Ω] in
theorem mean_bound (hx : ∀ ω i, i < L → |X ω i| = 1)
    (hs : s + n ≤ L) (hn : 0 < n) (ω : Ω) : |meanOn (X ω) s n| ≤ 1 := by
  unfold meanOn
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n), div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : ℕ) (hi : i ∈ Finset.Ico s (s+n)) : |X ω i| = 1 :=
    hx ω i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hs)
  rw [Finset.sum_congr rfl he]
  simp

/-- A parent deficit is at most one of its child deficits plus
the scale error. The index depends on the law, not on the sample. -/
theorem worst_child {I : Type*} [Fintype I] [Nonempty I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {q : Ω → I → ℝ}
    (hm : ∀ i, Measurable (fun x => q x i)) (hq : ∀ x i, |q x i| ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i j, i ≠ j → (∫ x, neg (q x i * q x j) ∂μ) ≤ c) :
    ∃ i, (∫ x, 1 - |avg w (q x)| ∂μ) ≤
      (∫ x, 1 - |q x i| ∂μ) + √(2 * c) := by
  let F (i : I) (x : Ω) := 1 - |q x i|
  have hf (i : I) : Integrable (F i) μ := by
    have hi : Integrable (fun x => q x i) μ :=
      (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa using hq x i)
    exact (integrable_const _).sub hi.abs
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ∫ x, F i x ∂μ) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have he (x : Ω) : 1 - |avg w (q x)| =
      (∑ j, w j * F j x) + loss w (q x) := by
    simp only [F, loss, mag, mul_sub, mul_one, Finset.sum_sub_distrib, hs]
    ring
  simp only [he]
  rw [integral_add (integrable_finsetSum _ (fun j _ => (hf j).const_mul (w j)))
    (integrable_loss hw hs hm hq), integral_finsetSum _ (fun j _ => (hf j).const_mul (w j))]
  refine add_le_add ?_ (expected_loss hw hs hm hq hc (fun a b h _ _ => hp a b h))
  simp only [integral_const_mul]
  calc
    _ ≤ ∑ j, w j * (∫ x, F i x ∂μ) := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hi j hj) (hw j)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem D_nonneg (v : ℝ) : 0 ≤ D v := by
  unfold D
  split
  · exact zero_le_one
  · rename_i h
    have hh : 1 ≤ log v := by linarith
    have hx := log_nonneg hh
    have hy : 0 < log v := by linarith
    exact le_min zero_le_one (by positivity)

omit [IsProbabilityMeasure μ] in
theorem oriented (hp : PairBound μ X β σ L)
    (hb : 0 < β) (hd : 0 < d) (hu : d ≤ 1) (hs : 2*d = 1-σ) (hσ : 0 ≤ σ)
    (hn : 2 ≤ n) (he : s+n ≤ L)
    {a u z t : ℕ} (ha : s ≤ a) (hz : z+t ≤ s+n) (hsep : a+u ≤ z)
    (hc : Child n ⌈(n : ℝ)^d⌉₊ u) (hc' : Child n ⌈(n : ℝ)^d⌉₊ t) :
    (∫ ω, neg (meanOn (X ω) a u * meanOn (X ω) z t) ∂μ) ≤ D (β/4 * (n : ℝ)^d) := by
  have h₁ := (child_bounds hn hd hu hc).1
  have h₂ := (child_bounds hn hd hu hc').1
  refine (hp a u z t h₁ h₂ hsep (hz.trans he)).trans (D_antitone (by positivity) ?_)
  have hlo : (0 : ℝ) < ((z+t-a : ℕ) : ℝ) :=
    by exact_mod_cast (show 0 < z+t-a by omega)
  have hhi : ((z+t-a : ℕ) : ℝ) ≤ n := by exact_mod_cast (show z+t-a ≤ n by omega)
  exact (strength hn hb hd hu hs hc hc').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hlo hhi (neg_nonpos.mpr hσ)) hb.le) (sqrt_nonneg _))

/-- The chosen child is a genuine subinterval and strictly shorter. -/
theorem descend (hm : ∀ i < L, Measurable (fun ω => X ω i))
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hp : PairBound μ X β σ L)
    (hb : 0 < β) (hd : 0 < d) (hu : d ≤ 1) (hs : 2*d = 1-σ) (hσ : 0 ≤ σ)
    (hn : 2 ≤ n) (he : s+n ≤ L) :
    ∃ a m, s ≤ a ∧ a+m ≤ s+n ∧ 0 < m ∧ m < n ∧ Child n ⌈(n : ℝ)^d⌉₊ m ∧
      deficit μ X s n ≤ deficit μ X a m + √(2 * D (β/4 * (n : ℝ)^d)) := by
  let b := ⌈(n : ℝ)^d⌉₊
  have hbr : 2 ≤ b ∧ b ≤ n := branches hn hd hu
  have hb' : 0 < b := by omega
  let : Nonempty (Fin b) := ⟨⟨0, hb'⟩⟩
  let q (ω : Ω) (i : Fin b) := meanOn (X ω) (s + off n b i) (len n b i)
  have hq (i : Fin b) : Measurable (fun ω => q ω i) :=
    measurable_mean hm ((inside s n b i).trans he)
  have hq₀ (ω : Ω) (i : Fin b) : |q ω i| ≤ 1 :=
    mean_bound hx ((inside s n b i).trans he)
      (rounded hb' hbr.2 (is_child n b i)).1 ω
  have ho (i j : Fin b) (h : i < j) :
      (∫ ω, neg (q ω i * q ω j) ∂μ) ≤ D (β/4 * (n : ℝ)^d) :=
    oriented hp hb hd hu hs hσ hn he (Nat.le_add_right s _)
      (inside s n b j) (consecutive s n b h) (is_child n b i) (is_child n b j)
  have hall (i j : Fin b) (h : i ≠ j) :
      (∫ ω, neg (q ω i * q ω j) ∂μ) ≤ D (β/4 * (n : ℝ)^d) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ho i j h
    · simp only [mul_comm (q _ i)]
      exact ho j i h
  obtain ⟨i, hi⟩ := worst_child (w := wt n b) (fun _ => by unfold wt; positivity)
    (weights (by omega) hb') hq hq₀ (D_nonneg _) hall
  have hc := is_child n b i
  have hlen := child_bounds hn hd hu hc
  have hlt : (len n b i : ℝ) < n := by
    have hnt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    refine hlen.2.2.trans_lt ?_
    simpa only [rpow_one] using
      rpow_lt_rpow_of_exponent_lt hnt (show 1 - d/2 < 1 by linarith)
  refine ⟨s + off n b i, len n b i, Nat.le_add_right _ _, inside s n b i,
    hlen.1, by exact_mod_cast hlt, hc, ?_⟩
  have hw (ω : Ω) : avg (wt n b) (q ω) = meanOn (X ω) s n :=
    weighted_mean _ _ _ hb' hbr.2
  simp only [hw] at hi
  exact hi

/-- A finite sequence of actual block sizes from the smallest
nonsingleton to the root. Its total cost controls the root deficit. -/
theorem extract_path (hm : ∀ i < L, Measurable (fun ω => X ω i))
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hp : PairBound μ X β σ L)
    (hb : 0 < β) (hd : 0 < d) (hu : d ≤ 1) (hs : 2*d = 1-σ) (hσ : 0 ≤ σ)
    (hn : 0 < n) (he : s+n ≤ L) :
    ∃ (k : ℕ) (N : ℕ → ℕ), (∀ j < k, 2 ≤ N j) ∧
      (∀ j, j + 1 < k → Child (N (j+1)) ⌈(N (j+1) : ℝ)^d⌉₊ (N j)) ∧
      (∀ j, j + 1 = k → N j = n) ∧
      deficit μ X s n ≤ ∑ j ∈ Finset.range k, √(2 * D (β / 4 * (N j : ℝ)^d)) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      refine ⟨0, fun _ => 0, by simp, by simp, by simp, ?_⟩
      have hh (ω : Ω) : |X ω s| = 1 := hx ω s (by omega)
      simp [deficit, meanOn, Nat.Ico_succ_singleton, hh]
    obtain ⟨a, m, _, hae, hm₀, hmn, hc, hcost⟩ :=
      descend hm hx hp hb hd hu hs hσ (by omega : 2 ≤ n) he
    obtain ⟨k, N, hsize, hstep, htop, hchild⟩ := ih m hmn hm₀ (hae.trans he)
    let M (j : ℕ) := if j < k then N j else n
    have hold (j : ℕ) (hj : j < k) : M j = N j := ite_eq_left hj
    have hnew : M k = n := ite_eq_right (lt_irrefl k)
    refine ⟨k+1, M, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j < k
      · rw [hold j hjk]
        exact hsize j hjk
      · rw [show j = k by omega, hnew]
        omega
    · intro j hj
      rw [hold j (by omega)]
      by_cases hjk : j + 1 < k
      · rw [hold (j+1) hjk]
        exact hstep j hjk
      · have heq : j + 1 = k := by omega
        rw [heq, hnew, htop j heq]
        exact hc
    · intro j hj
      rw [show j = k by omega, hnew]
    · rw [Finset.sum_range_succ, hnew]
      refine hcost.trans (add_le_add ?_ le_rfl)
      exact hchild.trans_eq (Finset.sum_congr rfl fun j hj => by
        rw [hold j (Finset.mem_range.mp hj)])

/-- A quantitative version before taking the temperature limit. -/
theorem interval_order (hm : ∀ i < L, Measurable (fun ω => X ω i))
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hp : PairBound μ X β σ L)
    (hb : 0 < β) (hB : 32 ≤ log (β / 4)) (hd : 0 < d) (hu : d ≤ 1)
    (hs : 2*d = 1-σ) (hσ : 0 ≤ σ) (hn : 0 < n) (he : s+n ≤ L) :
    deficit μ X s n ≤ bound β d (1 - d/2) := by
  obtain ⟨k, N, hsize, hstep, _, hcost⟩ := extract_path hm hx hp hb hd hu hs hσ hn he
  have hρ : 0 < 1 - d/2 := by linarith
  have hρ' : 1 - d/2 < 1 := by linarith
  have hchild (j : ℕ) (hj : j + 1 < k) :=
    (child_bounds (hsize _ hj) hd hu (hstep j hj)).2.2
  have hpath := path_series (v := fun j => β / 4 * (N j : ℝ)^d)
    hb hB hd hρ hρ' hsize hchild (fun _ _ => le_rfl)
  exact hcost.trans (hpath.trans (series hb hB hd hρ hρ').2)

universe u

/-- Uniform low-temperature order. The threshold precedes the choice of
volume, probability space and law. No independence is needed beyond
whatever establishes the two-interval estimate for that law. -/
theorem uniform_order {ε : ℝ} (hσ : 0 ≤ σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L →
      ∀ {S : Type u} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (Y : S → ℕ → ℝ),
      (∀ i < L, Measurable (fun ω => Y ω i)) →
      (∀ ω i, i < L → |Y ω i| = 1) → PairBound ν Y β σ L →
      deficit ν Y 0 L < ε ∧
      1 - ε < (∫ ω, meanOn (Y ω) 0 L ^ 2 ∂ν) ∧ (∫ ω, meanOn (Y ω) 0 L ^ 2 ∂ν) ≤ 1 := by
  let d := (1-σ)/2
  have hd : 0 < d := by unfold d; linarith
  have hd' : d ≤ 1 := by unfold d; linarith
  have hs : 2*d = 1-σ := by unfold d; ring
  have hb : Filter.Tendsto (fun β : ℝ => log (β / 4)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have ht := (bound_tendsto hd (1-d/2)).eventually (gt_mem_nhds
    (show 0 < ε/2 by linarith))
  apply Filter.eventually_atTop.1
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hb.eventually (Filter.eventually_ge_atTop 32), ht] with β hβ hB hsmall
  intro L hL S _ ν _ Y hm hx hp
  have hpart : 0 + L ≤ L := by omega
  have hf : deficit ν Y 0 L < ε/2 :=
    lt_of_le_of_lt (interval_order hm hx hp hβ hB hd hd' hs hσ hL hpart) hsmall
  have hm' := measurable_mean hm hpart
  have hx' := mean_bound hx hpart hL
  refine ⟨by linarith, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (overlap_square hm' hx' (le_refl (deficit ν Y 0 L)))
    linarith [sq_nonneg (max 0 (1-deficit ν Y 0 L) - 1),
      le_max_right (0 : ℝ) (1-deficit ν Y 0 L)]
  · have hh (ω : S) : meanOn (Y ω) 0 L ^ 2 ≤ 1 := by
      nlinarith [sq_abs (meanOn (Y ω) 0 L), hx' ω, abs_nonneg (meanOn (Y ω) 0 L)]
    have hi : Integrable (fun ω => meanOn (Y ω) 0 L ^ 2) ν := by
      apply (integrable_const (1 : ℝ)).mono' (hm'.pow_const 2).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by simpa using hh ω
    simpa using integral_mono hi (integrable_const (1 : ℝ)) hh

end

end ChainOrder

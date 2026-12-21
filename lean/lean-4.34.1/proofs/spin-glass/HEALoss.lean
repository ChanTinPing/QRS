module

public import HEAOrder
@[expose] public section

/-!
# The original binary losses, without grouping levels
-/

namespace HEA
open Real MeasureTheory SpinChain ChainOrder
noncomputable section

def binary (x y : ℝ) := if x*y < 0 then min |x| |y| else 0

private theorem binary_eq (x y : ℝ) :
    binary x y = (|x| + |y|)/2 - |(x+y)/2| := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold binary
  rcases lt_trichotomy x 0 with hx|hx|hx <;> rcases lt_trichotomy y 0 with hy|hy|hy
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx.le hy.le)),
      abs_of_neg hx, abs_of_neg hy, abs_of_neg (add_neg hx hy)]
    ring
  · subst y; simp
  · rw [ite_eq_left (mul_neg_of_neg_of_pos hx hy), abs_of_neg hx, abs_of_pos hy]
    rcases le_total (-x) y with h|h
    · rw [min_eq_left h, abs_of_nonneg (by linarith : 0 ≤ x+y)]; ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith : x+y ≤ 0)]; ring
  · subst x; simp
  · subst x y; simp
  · subst x; simp
  · rw [ite_eq_left (mul_neg_of_pos_of_neg hx hy), abs_of_pos hx, abs_of_neg hy]
    rcases le_total x (-y) with h|h
    · rw [min_eq_left h, abs_of_nonpos (by linarith : x+y ≤ 0)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ x+y)]; ring
  · subst y; simp
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg hx.le hy.le)),
      abs_of_pos hx, abs_of_pos hy, abs_of_pos (add_pos hx hy)]
    ring

private theorem grouping (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i =
      ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

def blockMean (f : ℕ → ℝ) (k i : ℕ) := meanOn f (i*size k) (size k)

private theorem merge (f : ℕ → ℝ) (k i : ℕ) :
    blockMean f (k+1) i =
      (blockMean f k (2*i) + blockMean f k (2*i+1)) / 2 := by
  have hh : size (k+1) = 2 * size k := by unfold size; rw [pow_succ']
  have he : i * size (k+1) = (2*i)*size k := by rw [hh]; ring
  have he' : (2*i+1)*size k = (2*i)*size k + size k := by ring
  have hmid : (2*i)*size k + size k ≤ (2*i)*size k + size (k+1) := by omega
  have hl := Finset.sum_Ico_consecutive f
    (Nat.le_add_right ((2*i)*size k) (size k)) hmid
  unfold blockMean meanOn
  rw [he,he',← hl,show (2*i)*size k + size (k+1) = (2*i)*size k + size k + size k by omega,
    hh,Nat.cast_mul,Nat.cast_ofNat]
  have hp := size_pos k
  field_simp

variable {n : ℕ}

/-- The kth entry uses the two halves of each block at level k+1. -/
def barLoss (n k : ℕ) (w : Replicas n) : ℝ :=
  (∑ i ∈ Finset.range (size (n-(k+1))),
    binary (blockMean (site w) k (2*i)) (blockMean (site w) k (2*i+1))) /
    size (n-(k+1))

def levelAbs (n k : ℕ) (w : Replicas n) : ℝ :=
  (∑ i ∈ Finset.range (size (n-k)), |blockMean (site w) k i|) / size (n-k)

theorem split (k : ℕ) (hk : k < n) (w : Replicas n) :
    barLoss n k w = levelAbs n k w - levelAbs n (k+1) w := by
  have hh : size (n-k) = 2 * size (n-(k+1)) := by
    rw [show n-k=n-(k+1)+1 by omega]
    unfold size
    rw [pow_succ']
  unfold barLoss levelAbs
  simp only [binary_eq, ← merge, Finset.sum_sub_distrib, ← Finset.sum_div,
    hh, Nat.cast_mul, Nat.cast_ofNat]
  rw [grouping (fun i => |blockMean (site w) k i|)]
  ring

theorem telescope (w : Replicas n) :
    ∑ k ∈ Finset.range n, barLoss n k w = 1 - |overlap w| := by
  let F := fun k => levelAbs n k w
  have h (k : ℕ) (hk : k ∈ Finset.range n) : barLoss n k w = -(F (k+1)-F k) := by
    rw [split _ (Finset.mem_range.mp hk),neg_sub]
  have h₀ : F 0 = 1 := by
    have he (i : ℕ) : |blockMean (site w) 0 i| = 1 := by
      change |meanOn (site w) (i*1) 1| = 1
      simp [meanOn, Nat.Ico_succ_singleton, abs_site]
    have hp := size_pos n
    simp [F,levelAbs,he,hp.ne']
  have h₁ : F n = |overlap w| := by
    unfold F levelAbs
    rw [Nat.sub_self,show size 0 = 1 from rfl]
    simp [blockMean,overlap]
  rw [Finset.sum_congr rfl h,Finset.sum_neg_distrib,Finset.sum_range_sub,h₁,h₀,neg_sub]

theorem sum_expected (β σ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, expect β σ n (barLoss n k) =
      1 - expect β σ n (fun w => |overlap w|) := by
  let : MeasurableSpace (Spin (size n)) := ⊤
  let : MeasurableSingletonClass (Spin (size n)) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hν,H⟩ := distribution β σ n
  simp only [← H]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [telescope]
  rw [integral_sub (integrable_const _) Integrable.of_finite]
  simp

open Filter
open scoped Topology

/-- The two limits use all dyadic depths, including the one-site model. -/
theorem limits {σ : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) :
    Tendsto (fun β => ⨆ n : ℕ, ∑ k ∈ Finset.range n, expect β σ n (barLoss n k))
      atTop (𝓝 0) ∧
    Tendsto (fun β => ⨅ n : ℕ, expect β σ n (fun z => overlap z ^ 2))
      atTop (𝓝 1) := by
  simp only [sum_expected]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨B,_,hB⟩ := low_temperature hσ hu (show 0 < ε/2 by linarith)
    filter_upwards [eventually_ge_atTop B] with β hb
    let f := fun n => 1 - expect β σ n (fun z => |overlap z|)
    have hh (n : ℕ) : f n ≤ ε/2 := (hB β hb n).1.le
    have hm : BddAbove (Set.range f) := ⟨ε/2,by rintro _ ⟨n,rfl⟩; exact hh n⟩
    have hn : 0 ≤ f 0 := sub_nonneg.mpr (hB β hb 0).2.1
    change dist (⨆ n, f n) 0 < ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn.trans (le_ciSup hm 0))]
    exact (ciSup_le hh).trans_lt (by linarith)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨B,_,hB⟩ := low_temperature hσ hu (show 0 < ε/2 by linarith)
    filter_upwards [eventually_ge_atTop B] with β hb
    let f := fun n => expect β σ n (fun z => overlap z ^ 2)
    have hh (n : ℕ) : 1 - ε/2 ≤ f n := (hB β hb n).2.2.1.le
    have hm : BddBelow (Set.range f) := ⟨1-ε/2,by rintro _ ⟨n,rfl⟩; exact hh n⟩
    have hn : f 0 ≤ 1 := (hB β hb 0).2.2.2
    change dist (⨅ n, f n) 1 < ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((ciInf_le hm 0).trans hn))]
    linarith [le_ciInf hh]

end
end HEA

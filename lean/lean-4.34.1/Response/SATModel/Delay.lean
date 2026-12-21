module

public import Response.SATModel.Star
@[expose] public section

/-!
The sum of the survival probabilities is the expected truncated failure
time. We bound its increments when one more variable may be deleted. The
deleted set is chosen *after* observing the formula.
-/
noncomputable section
namespace Response.SATModel
open Finset Walk Real
open scoped BigOperators

variable {n j r M : ℕ}

def area (n j M : ℕ) := ∑ k ∈ range (M+1), aliveProb n j k

theorem alive_mem [NeZero n] (j k : ℕ) : aliveProb n j k ∈ Set.Icc (0:ℝ) 1 :=
  run_unit _ _ live_mem _

theorem alive_mono [NeZero n] (k : ℕ) : Monotone (fun j => aliveProb n j k) := by
  intro j r h
  let X := @original n
  have hle : feasible n j ⊆ feasible n r := fun _ hu => Nat.le_trans hu h
  dsimp only [aliveProb]
  rw [run_live,run_live]
  exact sub_le_sub_left (run_antitone X k dead_antitone hle) _

theorem alive_antitone [NeZero n] (j : ℕ) : Antitone (aliveProb n j) :=
  live_antitone _ _

private theorem shift {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (m u : ℕ) :
    (∑ i ∈ range m, p i) ≤ u + ∑ i ∈ range m, p (i+u) := by
  have h : ∑ i ∈ range m, p i ≤ ∑ i ∈ range (u+m), p i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) (fun i _ _ => (hp i).1)
  have ht : ∑ i ∈ range u, p i ≤ (u:ℝ) := by
    simpa using sum_le_sum (s := range u) (fun i _ => (hp i).2)
  rw [sum_range_add] at h
  exact h.trans (add_le_add ht (le_of_eq (sum_congr rfl fun i _ => by rw [add_comm])))

theorem area_trade (hn : 0 < n) (j : ℕ) (hM : M ≤ 8*n) {t : ℕ} (ht : t^3 ≤ 8*n) :
    t * ((j:ℝ)+1) * (area n (j+1) M - area n j M - (t:ℝ)^3) ≤ 10000000000*n := by
  let : NeZero n := ⟨hn.ne'⟩
  have hs := shift (alive_mem (n := n) (j+1)) (M+1) (t^3)
  rw [Nat.cast_pow] at hs
  refine le_trans ?_ (delayed_increment hn j hM ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold area
  rw [sum_sub_distrib]
  linarith only [hs]

def fourth (x : ℝ) := √(√x)

theorem fourth_pow {x : ℝ} (hx : 0 ≤ x) : (fourth x)^4 = x := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,fourth,sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

theorem fourth_mono : Monotone fourth := fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt h)

theorem fourth_nn (x : ℝ) : 0 ≤ fourth x := sqrt_nonneg _

private theorem choose_shift (h : j < n) :
    ∃ t : ℕ, t^3 ≤ 8*n ∧ fourth n ≤ t * fourth ((j:ℝ)+1) ∧
      (t:ℝ) * fourth ((j:ℝ)+1) ≤ 2 * fourth n := by
  let a := fourth n
  let b := fourth ((j:ℝ)+1)
  have hb : 1 ≤ b := one_le_sqrt.mpr (one_le_sqrt.mpr (by simp))
  have hp : 0 < b := by linarith
  have hba : b ≤ a := fourth_mono (by exact_mod_cast h)
  let t := ⌈a/b⌉₊
  have hg : 1 ≤ a/b := (one_le_div hp).mpr hba
  have hl : a ≤ t * b := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hc : (t:ℝ) * b ≤ 2*a := by
    have hu : (t:ℝ) < a/b + 1 := Nat.ceil_lt_add_one (by linarith)
    have h' := (lt_div_iff₀ hp).mp (show (t:ℝ)-1 < a/b by linarith)
    linarith
  refine ⟨t,?_,hl,hc⟩
  have hm : (t:ℝ) ≤ 2*a :=
    (le_mul_of_one_le_right (Nat.cast_nonneg t) hb).trans hc
  have ha : 1 ≤ a := hb.trans hba
  have hh : a^4 = (n:ℝ) := fourth_pow (Nat.cast_nonneg _)
  have hh' : a^3 ≤ (n:ℝ) := by rw [← hh]; exact pow_le_pow_right₀ ha (by decide)
  have ht : (t:ℝ)^3 ≤ 8*(n:ℝ) := by
    have hi := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    rw [mul_pow] at hi
    linarith
  exact_mod_cast ht

private theorem fourth_difference (j : ℕ) :
    1 ≤ 4 * (fourth (j+1:ℝ) - fourth j) * fourth (j+1:ℝ)^3 := by
  let a := fourth (j+1:ℝ)
  let b := fourth j
  have ha : a^4 = j+1 := fourth_pow (by positivity)
  have hb : b^4 = j := fourth_pow (Nat.cast_nonneg _)
  have h0 : 0 ≤ a := fourth_nn _
  have h1 : 0 ≤ b := fourth_nn _
  have h2 := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 3*a^2+2*a*b+b^2 by positivity)
  change 1 ≤ 4*(a-b)*a^3
  linarith only [ha,hb,h2]

theorem area_increment (hj : j < n) (hM : M ≤ 8*n) :
    area n (j+1) M - area n j M ≤
      40000000032 * (fourth n)^3 * (fourth (j+1:ℝ) - fourth j) := by
  obtain ⟨t,ht,hl,hc⟩ := choose_shift hj
  let a := fourth n
  let b := fourth (j+1:ℝ)
  have ha : 1 ≤ a := one_le_sqrt.mpr (one_le_sqrt.mpr (by
    exact_mod_cast Nat.zero_lt_of_lt hj))
  have hb : 1 ≤ b := one_le_sqrt.mpr (one_le_sqrt.mpr (by simp))
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hs : a^4 = n := fourth_pow (Nat.cast_nonneg _)
  have he : b^4 = j+1 := fourth_pow (by positivity)
  let D := area n (j+1) M - area n j M
  have hm : b^3 * D ≤ 10000000008 * a^3 := by
    have h := area_trade (Nat.zero_lt_of_lt hj) j hM ht
    change (t:ℝ) * (j+1:ℝ) * (D - (t:ℝ)^3) ≤ _ at h
    rw [← hs,← he] at h
    have htt : 0 < (t:ℝ)*b := hp.trans_le hl
    apply le_of_mul_le_mul_left _ htt
    have up := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ (t:ℝ)*b by positivity) hc 3) htt.le
    have low := mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le 3)
    linarith only [up,h,low]
  apply le_of_mul_le_mul_left _ (pow_pos hq 3)
  refine hm.trans ?_
  have h := mul_le_mul_of_nonneg_left (fourth_difference j) (pow_nonneg hp.le 3)
  change 10000000008 * a^3 ≤ b^3 * (40000000032 * a^3 * (b - fourth j))
  change a^3 * 1 ≤ a^3 * (4*(b-fourth j)*b^3) at h
  linarith only [h]

theorem area_difference (hr : r ≤ n) (hM : M ≤ 8*n) :
    area n r M - area n 0 M ≤ 40000000032 * (fourth n)^3 * fourth r := by
  have h := sum_le_sum (s := range r) fun j hj => area_increment ((mem_range.mp hj).trans_le hr) hM
  simp_rw [← Nat.cast_succ] at h
  rw [sum_range_sub (fun j => area n j M), ← mul_sum,sum_range_sub (fun j => fourth j)] at h
  simpa [fourth] using h

#print axioms area_difference

end Response.SATModel

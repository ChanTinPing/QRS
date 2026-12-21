module

public import Response.Regular.FromCycles
@[expose] public section

/-! Small-subgraph conditioning before passing to the simple graph.
The input weights are restricted to simple configurations but retain
their original mass. The count can depend on the ordering of sockets. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {l : Filter ℕ}
    (w Y : (n : ℕ) → Ω n → ℝ)
    (X : (m n : ℕ) → Ω n → Fin m → ℕ)

def total (n : ℕ) := ∑ ω, w n ω

theorem mass_limit {r : ℕ → ℝ} {p : ℝ}
    (base : ∀ m x, Tendsto (fun n => cell (w n) (X m n) x) l
      (𝓝 (p * atom (firstN r m) x))) : Tendsto (total w) l (𝓝 p) := by
  unfold total
  simpa [atom, cell, Subsingleton.elim (X 0 _ _) (fun _ => 0)] using
    base 0 (fun _ => 0)

private theorem sum_div {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by simp only [div_eq_mul_inv, sum_mul]

/-- Only point masses at finitely many allowed cycle lengths are required
after screening. All constants are on the original pairing scale. -/
theorem raw_conditioning
    (hw : ∀ n ω, 0 ≤ w n ω) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V)
    (base : ∀ m x, Tendsto (fun n => cell (w n) (X m n) x) l
      (𝓝 (p * atom (firstN r m) x)))
    (bias : ∀ m x, Tendsto (fun n => biased (w n) (Y n) (X m n) x) l
      (𝓝 (c * atom (fun i => firstN r m i * firstN a m i) x)))
    (upper : ∀ z > c^2 / p * exp V, ∀ᶠ n in l, second (w n) (Y n) < z) :
    Tendsto (fun n => zeroProb (w n) (Y n) / total w n) l (𝓝 0) := by
  let W (n : ℕ) (ω : Ω n) := w n ω / total w n
  let Z (n : ℕ) (ω : Ω n) := Y n ω * (total w n / c)
  have ht := mass_limit w X base
  have he := ht.eventually (lt_mem_nhds hp)
  have hn (n : ℕ) (ω : Ω n) : 0 ≤ W n ω :=
    div_nonneg (hw n ω) (sum_nonneg fun i _ => hw n i)
  have hnorm : ∀ᶠ n in l, ∑ ω, W n ω = 1 := by
    filter_upwards [he] with n h
    unfold W
    rw [← sum_div]
    exact div_self h.ne'
  have hb (m : ℕ) (x : Fin m → ℕ) :
      Tendsto (fun n => cell (W n) (X m n) x) l (𝓝 (atom (firstN r m) x)) := by
    have h := (base m x).div ht hp.ne'
    rw [mul_div_cancel_left₀ _ hp.ne'] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply, cell, W, sum_div, ite_div, zero_div]
  have hy (m : ℕ) (x : Fin m → ℕ) :
      Tendsto (fun n => biased (W n) (Z n) (X m n) x) l
        (𝓝 (atom (fun i => firstN r m i * firstN a m i) x)) := by
    have h := (bias m x).div_const c
    rw [mul_div_cancel_left₀ _ hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [he] with n hn'
    simp only [biased, sum_div, ite_div, zero_div, W, Z]
    apply sum_congr rfl
    intro ω _
    split
    · field_simp [hn'.ne']
    · rfl
  have hu (u : ℝ) (hu : exp V < u) : ∀ᶠ n in l, second (W n) (Z n) < u := by
    obtain ⟨z,hz,hz'⟩ := exists_between (mul_lt_mul_of_pos_left hu
      (show 0 < c^2 / p by positivity))
    have hz0 : z * (p / c^2) < u := by
      convert mul_lt_mul_of_pos_right hz' (show 0 < p / c^2 by positivity) using 1
      field_simp
    filter_upwards [he, upper z hz, ((ht.div_const (c^2)).const_mul z).eventually
      (gt_mem_nhds hz0)] with n h h' hz''
    refine lt_trans (le_of_eq ?_ |>.trans_lt (mul_lt_mul_of_pos_right h'
      (show 0 < total w n / c^2 by positivity))) hz''
    simp only [second, W, Z, sum_mul]
    exact sum_congr rfl fun ω _ => by field_simp [h.ne']
  refine (simple_conditioning W Z X hn hnorm hr hk ha sum hb hy hu).congr' ?_
  filter_upwards [he] with n h
  simp only [zeroProb, W, Z, mul_eq_zero, div_eq_zero_iff, h.ne', hc.ne', or_false, sum_div]
  exact sum_congr rfl fun ω _ => by ring

#print axioms raw_conditioning
end Response.Regular.PairingLimit

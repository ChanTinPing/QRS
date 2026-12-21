module

public import Response.Regular.Hellinger
public import Response.Regular.Reversal
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def rareMass (t x y : ℝ) (a b rare : Bool) :=
  if rare then y else gauge t x y a b

def defect (C r : ℝ) (rare : Bool) :=
  if rare then log (1+C/r) else 0

theorem defect_pos {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) (e : Bool) :
    0 ≤ defect C r e := by
  unfold defect
  split
  · exact log_nonneg (le_add_of_nonneg_right (div_nonneg hc hr))
  · exact le_rfl

theorem defect_cost {C r τ : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) (ht : 0 < τ)
    (e : Bool) (he : e = true → r ≤ τ) :
    r * defect C r e ≤ τ*(1+log (1+C/τ)) := by
  have a : 0 ≤ log (1+C/τ) := log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases hr.eq_or_lt with eq|pr
  · rw [← eq,zero_mul]; positivity
  cases e with
  | false => simp only [defect,Bool.false_eq_true,↓reduceIte,mul_zero]; positivity
  | true =>
    have b := he rfl
    have h : 1+C/r ≤ (1+C/τ)*(τ/r) := by
      rw [← mul_div_assoc,le_div_iff₀ pr]
      field_simp
      linarith
    have u := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity)] at u
    have v := log_le_sub_one_of_pos (div_pos ht pr)
    have w := mul_le_mul_of_nonneg_left (u.trans (add_le_add_right v _)) hr
    simp only [defect,↓reduceIte]
    linarith only [w, mul_div_cancel₀ τ pr.ne',hr,mul_le_mul_of_nonneg_right b a]

theorem compare_rare {t x y r C : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (pr : 0 < r) (hc : 0 ≤ C)
    (dom : r*x ≤ C*y) (a b e : Bool) :
    gauge t x y a b ≤ rareMass t x y a b e * exp (defect C r e) := by
  cases e with
  | false => simp [rareMass,defect]
  | true =>
    have g := gauge_bounds ht hb hx hy a b
    have j : x ≤ y*(C/r) := by
      rw [← mul_div_assoc,le_div_iff₀ pr]
      nlinarith
    simp only [rareMass,defect,↓reduceIte,exp_log (show 0 < 1+C/r by positivity)]
    linarith only [j,g.2.2,(gauge_bounds ht hb hx hy b a).1,
      mul_nonneg (show 0 ≤ t/3 by positivity) (sq_nonneg (√x-√y))]

theorem rare_test {t x y r s C R P Q : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (pr : 0 < r) (ps : 0 < s) (hc : 0 ≤ C)
    (dom : r*x ≤ C*y) (dom' : s*x ≤ C*y) (a b e f : Bool)
    (pR : 0 < R) (pP : 0 < P) (pQ : 0 < Q) (bal : P*Q = y*R) :
    x/R ≤ (rareMass t x y a b e/P) * (rareMass t x y b a f/Q) *
      exp (defect C r e + defect C s f) := by
  have l := compare_rare ht hb hx hy pr hc dom a b e
  have h := compare_rare ht hb hx hy ps hc dom' b a f
  have g := gauge_bounds ht hb hx hy a b
  have k := g.2.1.trans (mul_le_mul l h (gauge_bounds ht hb hx hy b a).1 (g.1.trans l))
  rw [div_mul_div_comm,div_mul_eq_mul_div,div_le_div_iff₀ pR (mul_pos pP pQ), bal,exp_add]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right k pR.le).trans_eq (by ring))

variable {B : Type*} [Fintype B]

/-- Uniform bound on the reversal defect after replacing all rows of
mass at most τ. Zero-mass rows are included. -/
theorem defect_sum (H : B → B → ℝ) (sym : ∀ a b, H a b = H b a)
    (nn : ∀ a b, 0 ≤ H a b) (rare : B → Bool) {C τ : ℝ}
    (hc : 0 ≤ C) (ht : 0 < τ) (he : ∀ a, rare a = true → (∑ b, H a b) ≤ τ) :
    let e := fun a => defect C (∑ b, H a b) (rare a)
    (∑ a, ∑ b, H a b * (e a + e b)) ≤
      2 * (∑ a, if rare a then (1:ℝ) else 0) * (τ*(1+log (1+C/τ))) := by
  intro e
  have row (a : B) : (∑ b, H a b) * e a ≤
      (if rare a then (1:ℝ) else 0) * (τ*(1+log (1+C/τ))) := by
    have b := defect_cost hc (Finset.sum_nonneg fun b _ => nn a b) ht (rare a) (he a)
    cases g : rare a
    · simp [e,g,defect]
    · simpa [e,g] using b
  have h := Finset.sum_le_sum (s:=Finset.univ) fun a _ => row a
  rw [← Finset.sum_mul] at h
  have rev : (∑ a, ∑ b, H a b * e b) = ∑ a, (∑ b, H a b) * e a := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [sym]
  simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [rev]
  linarith only [h]

theorem rare_gain (hard rare : B → Bool) {t τ K : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hk : 0 ≤ K)
    (H W : B → B → ℝ) (hx : ∀ a b, 0 ≤ H a b) (hy : ∀ a b, 0 ≤ W a b)
    (sx : ∀ a b, H a b = H b a) (sy : ∀ a b, W a b = W b a)
    (unit : ∑ a, ∑ b, H a b = 1)
    (he : ∀ a, rare a = true → (∑ b, H a b) ≤ τ)
    (cap : ∀ a, (∑ b, W a b) ≤ K * (∑ b, H a b)) :
    (∑ a, ∑ b, rareMass t (H a b) (W a b) (hard a) (hard b) (rare a)) +
      t/6 * (∑ a, ∑ b, (√(H a b) - √(W a b))^2) ≤
      (1 + ∑ a, ∑ b, W a b)/2 + (∑ a, if rare a then (1:ℝ) else 0) * (K*τ) := by
  have row (a : B) : (∑ b, rareMass t (H a b) (W a b) (hard a) (hard b) (rare a)) ≤
      (∑ b, gauge t (H a b) (W a b) (hard a) (hard b)) +
      (if rare a then (1:ℝ) else 0) * (K*τ) := by
    cases e : rare a
    · simp [rareMass]
    · simp only [rareMass,↓reduceIte, one_mul]
      exact ((cap a).trans (mul_le_mul_of_nonneg_left (he a e) hk)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun b _ =>
          (gauge_bounds ht hb (hx _ _) (hy _ _) _ _).1))
  have h := Finset.sum_le_sum (s:=Finset.univ) fun a _ => row a
  rw [Finset.sum_add_distrib,← Finset.sum_mul (s:=Finset.univ) (a:=K*τ)] at h
  linarith only [h,gauge_mass hard ht hb H W hx hy sx sy unit]

/-- No additive error independent of divergence, even when a row vanishes. -/
theorem rare_number (r μ : B → ℝ) (rare : B → Bool) {τ u : ℝ} (hu : 0 < u)
    (small : 4 * τ ≤ u) (hr : ∀ a, 0 ≤ r a) (hm : ∀ a, u ≤ μ a)
    (he : ∀ a, rare a = true → r a ≤ τ) :
    (∑ a, if rare a then (1:ℝ) else 0) ≤ (4/u) * ∑ a, cost (r a) (μ a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have pos := hu.trans_le (hm a)
  split
  next g =>
    have h : 2*√(r a) ≤ √(μ a) := by
      nlinarith [sq_sqrt (hr a),sq_sqrt pos.le,sqrt_nonneg (μ a),he a g,hm a]
    rw [div_mul_eq_mul_div,le_div_iff₀ hu]
    nlinarith [hm a,hellinger (hr a) pos,sq_sqrt pos.le,
      mul_self_le_mul_self (sqrt_nonneg (μ a)) (show √(μ a) ≤ 2*(√(μ a)-√(r a)) by linarith)]
  next => exact mul_nonneg (by positivity) (cost_nonneg (hr a) pos)

/-- Row normalization and exceptional modification combined.
The entire penalty is proportional to the port divergence. -/
theorem rare_logs (hard rare : B → Bool) {t τ K C u : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hτ : 0 < τ) (hk : 0 ≤ K)
    (hc : 0 ≤ C) (hu : 0 < u) (small : 4*τ ≤ u)
    (H W : B → B → ℝ) (μ Z : B → ℝ)
    (hx : ∀ a b, 0 ≤ H a b) (hy : ∀ a b, 0 ≤ W a b)
    (sx : ∀ a b, H a b = H b a) (sy : ∀ a b, W a b = W b a)
    (unit : ∑ a, ∑ b, H a b = 1)
    (he : ∀ a, rare a = true → (∑ b, H a b) ≤ τ)
    (cap : ∀ a, (∑ b, W a b) ≤ K * (∑ b, H a b))
    (hm : ∀ a, u ≤ μ a) (hz : ∀ a, 0 < Z a)
    (norm : ∀ a, (∑ b, H a b) * Z a =
      ∑ b, rareMass t (H a b) (W a b) (hard a) (hard b) (rare a)) :
    let r := fun a => ∑ b, H a b
    let e := fun a => defect C (r a) (rare a)
    (∑ a, r a * log (Z a)) + (∑ a, ∑ b, H a b * (e a + e b))/2 ≤
      ((∑ a, ∑ b, W a b) - 1)/2 -
      t/6 * (∑ a, ∑ b, (√(H a b) - √(W a b))^2) +
      4/u * (∑ a, cost (r a) (μ a)) * (τ*(K+1+log (1+C/τ))) := by
  intro r e
  have nn (a) : 0 ≤ r a := Finset.sum_nonneg fun b _ => hx a b
  have row (a) : r a * log (Z a) ≤
      (∑ b, rareMass t (H a b) (W a b) (hard a) (hard b) (rare a)) - r a := by
    rw [← norm,show (∑ b,H a b) = r a from rfl]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hz a)) (nn a)]
  have s := Finset.sum_le_sum (s:=Finset.univ) fun a _ => row a
  rw [Finset.sum_sub_distrib,show (∑ a, r a) = 1 from unit] at s
  have a := rare_gain hard rare ht hb hk H W hx hy sx sy unit he cap
  have b := defect_sum H sx hx rare hc hτ he
  have h := rare_number r μ rare hu small nn hm he
  have l : 0 ≤ log (1+C/τ) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have v := mul_le_mul_of_nonneg_right h (show 0 ≤ τ*(K+1+log (1+C/τ)) by positivity)
  dsimp only [e,r] at *
  linarith only [s,a,b,v]

end Response.Regular

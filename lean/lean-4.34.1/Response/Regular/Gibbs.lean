module

public import Response.Regular.Entropy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]

def fiber (c : Ω → B) (p : Ω → ℝ) (b : B) : ℝ :=
  ∑ x, if c x = b then p x else 0

omit [Fintype B] in
theorem fiber_pos {c : Ω → B} {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {x : Ω}
    (hx : 0 < p x) : 0 < fiber c p (c x) := by
  unfold fiber
  exact Finset.sum_pos' (fun y _ => by split <;> simp [hp])
    ⟨x,Finset.mem_univ x,by simpa using hx⟩

theorem integrate_fiber (c : Ω → B) (p : Ω → ℝ) (w : B → ℝ) :
    (∑ x, p x * w (c x)) = ∑ b, fiber c p b * w b := by
  unfold fiber
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b x => (if c x = b then p x else 0) * w b)]
  simp [ite_mul]

theorem entropy_test {p q t : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ht : ∀ x, 0 ≤ t x) (supp : ∀ x, 0 < p x → 0 < q x ∧ 0 < t x)
    (norm : ∑ x, q x * t x ≤ ∑ x, p x) :
    ∑ x, p x * log (t x) ≤ ∑ x, p x * log (p x / q x) := by
  have aux (x : Ω) :
      p x * log (t x) + p x - q x * t x ≤ p x * log (p x / q x) := by
    rcases (hp x).eq_or_lt with z | pos
    · rw [← z]; simpa using mul_nonneg (hq x) (ht x)
    obtain ⟨h1,h2⟩ := supp x pos
    have h := cost_nonneg pos.le (mul_pos h1 h2)
    unfold cost at h
    rw [log_div pos.ne' (mul_pos h1 h2).ne', log_mul h1.ne' h2.ne'] at h
    rw [log_div pos.ne' h1.ne']
    linarith
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun x _ => aux x)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at agg
  linarith

/-- Conditional Gibbs inequality in (7). The normalizer may be any
positive upper bound. The likelihood test can vanish off actual support. -/
theorem conditional_test (c : Ω → B) {p q t : Ω → ℝ} (G : B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (ht : ∀ x, 0 ≤ t x)
    (supp : ∀ x, 0 < p x → 0 < q x ∧ 0 < t x)
    (ref : ∀ b, 0 < fiber c q b) (pos : ∀ b, 0 < G b)
    (norm : ∀ b, fiber c (fun x => q x*t x) b ≤ fiber c q b * G b) :
    (∑ x, p x * log (t x)) +
      (∑ b, fiber c p b * log (fiber c p b / fiber c q b)) -
      (∑ b, fiber c p b * log (G b)) ≤ ∑ x, p x * log (p x / q x) := by
  have fp (b : B) : 0 ≤ fiber c p b :=
    Finset.sum_nonneg fun x _ => by split <;> simp [hp]
  let w := fun b => fiber c p b / fiber c q b / G b
  have wp (b : B) : 0 ≤ w b :=
    div_nonneg (div_nonneg (fp b) (ref b).le) (pos b).le
  have wx (x : Ω) (h : 0 < p x) : 0 < w (c x) :=
    div_pos (div_pos (fiber_pos hp h) (ref _)) (pos _)
  have total : ∑ x, q x * (t x * w (c x)) ≤ ∑ x, p x := by
    simp only [← mul_assoc]
    rw [integrate_fiber c (fun x => q x*t x) w]
    have sum : (∑ x, p x) = ∑ b, fiber c p b := by
      simpa using integrate_fiber c p (fun _ => 1)
    rw [sum]
    apply Finset.sum_le_sum
    intro b _
    refine (mul_le_mul_of_nonneg_right (norm b) (wp b)).trans ?_
    unfold w
    have := ref b
    have := pos b
    field_simp
    exact le_rfl
  have h := entropy_test hp hq (fun x => mul_nonneg (ht x) (wp (c x)))
    (fun x hx => ⟨(supp x hx).1,mul_pos (supp x hx).2 (wx x hx)⟩) total
  rw [← integrate_fiber c p (fun b => log (fiber c p b / fiber c q b)),
    ← integrate_fiber c p (fun b => log (G b)), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h
  rcases (hp x).eq_or_lt with z | hpos
  · simp [← z]
  rw [log_mul (supp x hpos).2.ne' (wx x hpos).ne']
  unfold w
  rw [log_div (div_pos (fiber_pos hp hpos) (ref _)).ne' (pos _).ne']
  exact le_of_eq (by ring)

end Response.Regular

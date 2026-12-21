module

public import Response.Regular.Gauge
public import Response.Regular.Gibbs
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype B] [Fintype Ω]

/-- Reversal converts the product criterion into an edge entropy gain.
The error e is zero on unmodified pairs, with no assumption on e elsewhere. -/
theorem reverse_log {H R T e : B → B → ℝ} (sym : ∀ a b, H a b = H b a)
    (pos : ∀ a b, 0 ≤ H a b)
    (support : ∀ a b, 0 < H a b → 0 < R a b ∧ 0 < T a b)
    (test : ∀ a b, 0 < H a b →
      H a b / R a b ≤ T a b * T b a * exp (e a b)) :
    (∑ a, ∑ b, H a b * log (H a b / R a b)) ≤
    2*(∑ a, ∑ b, H a b * log (T a b)) + ∑ a, ∑ b, H a b * e a b := by
  have point (a b : B) :
      H a b * log (H a b / R a b) ≤ H a b * log (T a b) +
        H b a * log (T b a) + H a b * e a b := by
    rw [sym b a]
    rcases (pos a b).eq_or_lt with z | h
    · simp [← z]
    have t1 := (support a b h).2
    have t2 := (support b a (by rw [sym b a]; exact h)).2
    have l := log_le_log (div_pos h (support a b h).1) (test a b h)
    rw [log_mul (mul_pos t1 t2).ne' (exp_pos _).ne', log_mul t1.ne' t2.ne', log_exp] at l
    linarith only [mul_le_mul_of_nonneg_left l h.le]
  have agg := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => point a b
  simp only [Finset.sum_add_distrib] at agg
  rw [Finset.sum_comm (f := fun a b => H b a * log (T b a))] at agg
  linarith only [agg]

/-- Cancellation of the two reference marginals. Here x is the port mass,
r,s the two actual row masses, a,b the corresponding reference masses
and J the symmetric compatibility kernel. -/
theorem gauge_product {x J r s a b t : ℝ} (hx : 0 ≤ x) (hJ : 0 < J)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (u v : Bool) :
    x / (J*a*b) ≤
      gauge t x (J*r*s) u v / (r*J*b) * (gauge t x (J*r*s) v u / (s*J*a)) := by
  have h := (gauge_bounds ht ht' hx (by positivity : 0 ≤ J*r*s) u v).2.1
  field_simp
  linarith only [h]

def PortLaw (p : Ω → ℝ) {d : ℕ} (ports : Ω → Fin d → B × B) (H : B → B → ℝ) : Prop :=
  ∀ g : B → B → ℝ, (∑ ω, p ω * ∑ j, g (ports ω j).1 (ports ω j).2) =
    d * (∑ a, ∑ b, H a b * g a b)

/-- Evaluation of the normalized product test in terms of the empirical
port distribution. Only sampled words need positive tests. -/
theorem log_product {p : Ω → ℝ} {d : ℕ} {ports : Ω → Fin d → B × B}
    {H T : B → B → ℝ} {Z : B → ℝ} (law : PortLaw p ports H)
    (hp : ∀ ω, 0 ≤ p ω) (hz : ∀ a, 0 < Z a)
    (ht : ∀ ω, 0 < p ω → ∀ j, 0 < T (ports ω j).1 (ports ω j).2) :
    (∑ ω, p ω * log (∏ j, T (ports ω j).1 (ports ω j).2 / Z (ports ω j).1)) =
      d * ((∑ a, ∑ b, H a b * log (T a b)) -
        ∑ a, (∑ b, H a b) * log (Z a)) := by
  have eq := law (fun a b => log (T a b) - log (Z a))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at eq
  rw [mul_sub, ← eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rcases (hp ω).eq_or_lt with z | h
  · simp [← z]
  rw [log_prod (fun j _ => (div_pos (ht ω h j) (hz _)).ne')]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => log_div (ht ω h j).ne' (hz _).ne'


variable [DecidableEq B]

/-- A finite version of Warning II (7), including explicit error on pairs
where the directional test is modified. No asymptotic hypotheses. -/
theorem directional_bound (c : Ω → B) {p q : Ω → ℝ} {d : ℕ}
    {ports : Ω → Fin d → B × B} {H R T e : B → B → ℝ} {Z G : B → ℝ}
    (law : PortLaw p ports H) (sym : ∀ a b, H a b = H b a)
    (pos : ∀ a b, 0 ≤ H a b)
    (support : ∀ a b, 0 < H a b → 0 < R a b ∧ 0 < T a b)
    (test : ∀ a b, 0 < H a b → H a b / R a b ≤ T a b * T b a * exp (e a b))
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (ht : ∀ a b, 0 ≤ T a b) (hz : ∀ a, 0 < Z a)
    (supp : ∀ ω, 0 < p ω → 0 < q ω ∧ ∀ j, 0 < T (ports ω j).1 (ports ω j).2)
    (ref : ∀ b, 0 < fiber c q b) (hg : ∀ b, 0 < G b)
    (norm : ∀ b, fiber c (fun ω => q ω *
      (∏ j, T (ports ω j).1 (ports ω j).2 / Z (ports ω j).1)) b ≤ fiber c q b * G b) :
    (d:ℝ)/2 * (∑ a, ∑ b, H a b * log (H a b / R a b)) -
      (∑ ω, p ω * log (p ω / q ω)) ≤
    -(∑ b, fiber c p b * log (fiber c p b / fiber c q b)) +
      d * (∑ a, (∑ b, H a b) * log (Z a)) +
      (∑ b, fiber c p b * log (G b)) +
      (d:ℝ)/2 * (∑ a, ∑ b, H a b * e a b) := by
  have g := conditional_test c G hp hq
    (fun ω => Finset.prod_nonneg fun j _ =>
      div_nonneg (ht (ports ω j).1 (ports ω j).2) (hz (ports ω j).1).le)
    (fun ω hω => ⟨(supp ω hω).1, Finset.prod_pos fun j _ =>
      div_pos ((supp ω hω).2 j) (hz _)⟩) ref hg norm
  rw [log_product law hp hz (fun ω hω => (supp ω hω).2)] at g
  linarith only [g,mul_le_mul_of_nonneg_left (reverse_log sym pos support test)
    (Nat.cast_nonneg (α := ℝ) d)]

end Response.Regular

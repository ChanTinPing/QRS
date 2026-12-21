module

public import Response.Regular.Rare
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B]

/-- Warning II (7)–(8), including the exceptional rows. Here W is weighted
by the row mass, P is that mass times the product transition matrix.
The conditional star normalization G still has to be estimated. -/
theorem finite_directional (c : Ω → B) {p q : Ω → ℝ} {d : ℕ}
    {ports : Ω → Fin d → B × B} {H R T W P : B → B → ℝ} {μ Z G : B → ℝ}
    (hard rare : B → Bool) {t τ K C u : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hτ : 0 < τ) (hk : 0 ≤ K)
    (hc : 0 ≤ C) (hu : 0 < u) (small : 4*τ ≤ u)
    (law : PortLaw p ports H) (sym : ∀ a b, H a b = H b a)
    (pos : ∀ a b, 0 ≤ H a b) (hy : ∀ a b, 0 ≤ W a b) (sy : ∀ a b, W a b = W b a)
    (unit : ∑ a, ∑ b, H a b = 1)
    (he : ∀ a, rare a = true → (∑ b, H a b) ≤ τ)
    (cap : ∀ a, (∑ b, W a b) ≤ K * (∑ b, H a b))
    (hm : ∀ a, u ≤ μ a) (hz : ∀ a, 0 < Z a)
    (scale : ∀ a, (∑ b, H a b) * Z a =
      ∑ b, rareMass t (H a b) (W a b) (hard a) (hard b) (rare a))
    (dom : ∀ a b, (∑ j, H a j) * H a b ≤ C * W a b)
    (support : ∀ a b, 0 < H a b → 0 < R a b ∧ 0 < T a b)
    (ratio : ∀ a b, 0 < H a b → 0 < P a b ∧ P a b * P b a = W a b * R a b ∧
      T a b = rareMass t (H a b) (W a b) (hard a) (hard b) (rare a) / P a b)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hT : ∀ a b, 0 ≤ T a b)
    (supp : ∀ ω, 0 < p ω → 0 < q ω ∧ ∀ j, 0 < T (ports ω j).1 (ports ω j).2)
    (ref : ∀ b, 0 < fiber c q b) (hg : ∀ b, 0 < G b)
    (norm : ∀ b, fiber c (fun ω => q ω *
      (∏ j, T (ports ω j).1 (ports ω j).2 / Z (ports ω j).1)) b ≤ fiber c q b * G b) :
    let r := fun a => ∑ b, H a b
    (d:ℝ)/2 * (∑ a, ∑ b, H a b * log (H a b / R a b)) -
      (∑ ω, p ω * log (p ω / q ω)) ≤
    -(∑ b, fiber c p b * log (fiber c p b / fiber c q b)) +
      d * (((∑ a, ∑ b, W a b) - 1)/2 -
        t/6 * (∑ a, ∑ b, (√(H a b) - √(W a b))^2) +
        4/u * (∑ a, cost (r a) (μ a)) * (τ*(K+1+log (1+C/τ)))) +
      (∑ b, fiber c p b * log (G b)) := by
  intro r
  let e := fun a => defect C (r a) (rare a)
  have pr (a b) (h : 0 < H a b) : 0 < r a :=
    h.trans_le (Finset.single_le_sum (f:=H a) (fun j _ => pos a j) (Finset.mem_univ b))
  have test (a b) (h : 0 < H a b) : H a b / R a b ≤ T a b * T b a * exp (e a + e b) := by
    have h' : 0 < H b a := by rw [sym b a]; exact h
    obtain ⟨l,eq,ta⟩ := ratio a b h
    obtain ⟨l',_,tb⟩ := ratio b a h'
    have dom' := dom b a
    rw [sym b a,sy b a] at tb dom'
    rw [ta,tb]
    exact rare_test ht hb (pos _ _) (hy _ _) (pr a b h) (pr b a h') hc
      (dom a b) dom' _ _ _ _ (support a b h).1 l l' eq
  have k := directional_bound c law sym pos support test hp hq hT hz supp ref hg norm
  have j := rare_logs hard rare ht hb hτ hk hc hu small H W μ Z pos hy sym sy unit he cap hm hz scale
  have b := mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) d)
  dsimp only [e,r] at *
  linarith only [b,k]

end Response.Regular

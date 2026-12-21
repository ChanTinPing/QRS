module

public import Response.Regular.Absorb
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B]

private theorem total_fiber (c : Ω → B) (x : Ω → ℝ) (n : ∑ i, x i = 1) :
    ∑ b, fiber c x b = 1 := by
  simpa using (integrate_fiber c x (fun _ => 1)).symm.trans (by simpa using n)

/-- Finite sufficient conditions for uniqueness in Warning II (1).
The product-table relation, the local star estimates, the port comparison
and the compatibility-kernel bound are explicit inputs. -/
theorem low_unique (c : Ω → B) {p q : Ω → ℝ} {d : ℕ}
    {ports : Ω → Fin d → B × B} {H R T W P : B → B → ℝ} {μ Z G : B → ℝ}
    (hard rare : B → Bool) {t τ K C u : ℝ}
    (ht : 0 < t) (hb : t ≤ 1/2) (hτ : 0 < τ) (hk : 0 ≤ K)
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
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 < q ω)
    (hT : ∀ a b, 0 ≤ T a b)
    (supp : ∀ ω, 0 < p ω → 0 < q ω ∧ ∀ j, 0 < T (ports ω j).1 (ports ω j).2)
    (ref : ∀ b, 0 < fiber c q b) (hg : ∀ b, 0 < G b)
    (norm : ∀ b, fiber c (fun ω => q ω *
      (∏ j, T (ports ω j).1 (ports ω j).2 / Z (ports ω j).1)) b ≤ fiber c q b * G b)
    (np : ∑ ω, p ω = 1) (nq : ∑ ω, q ω = 1)
    (hd : 0 < (d:ℝ)) {S A : ℝ} (ha : 0 ≤ A)
    (balance : ∀ a b, W a b * (μ a * μ b) =
      R a b * ((∑ j, H a j) * (∑ j, H b j))) :
    let r := fun a => ∑ b, H a b
    let D := ∑ a, cost (r a) (μ a)
    let D₀ := ∑ b, cost (fiber c p b) (fiber c q b)
    let E := ∑ a, ∑ b, (√(H a b)-√(W a b))^2
    let w := 4/u * (τ*(K+1+log (1+C/τ)))
    D ≤ 544*D₀ + S*E →
    (∑ a, ∑ b, W a b) - 1 ≤ A*D →
    (∑ b, fiber c p b * log (G b)) ≤ D₀/4 + d*t/12*E →
    d*(A/2+w)*544 ≤ 1/4 → d*(A/2+w)*S ≤ d*t/24 →
    0 ≤ (d:ℝ)/2 * (∑ a, ∑ b, H a b * log (H a b / R a b)) -
      (∑ ω, p ω * log (p ω / q ω)) → p = q := by
  intro r D D₀ E w edge mass star smallD smallE feasible
  have hr (a) : 0 ≤ r a := Finset.sum_nonneg fun b _ => pos a b
  have hμ (a) := hu.trans_le (hm a)
  have hp₀ (b) : 0 ≤ fiber c p b :=
    Finset.sum_nonneg fun i _ => by split; exact hp _; exact le_rfl
  have nn : 0 ≤ D := Finset.sum_nonneg fun a _ => cost_nonneg (hr a) (hμ a)
  have nc : 0 ≤ D₀ := Finset.sum_nonneg fun b _ => cost_nonneg (hp₀ b) (ref b)
  have ne : 0 ≤ E := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have nw : 0 ≤ A/2+w := by
    have l : 0 ≤ log (1+C/τ) := log_nonneg (le_add_of_nonneg_right (by positivity))
    unfold w
    positivity
  have b := finite_directional c hard rare ht.le hb hτ hk hc hu small law sym pos hy sy
    unit he cap hm hz scale dom support ratio hp (fun i => (hq i).le) hT supp ref hg norm
  have n := cost_total _ _ (total_fiber c p np) (total_fiber c q nq)
  dsimp only at b
  rw [← n] at b
  obtain ⟨dz,ez⟩ := absorb_low hd ht nn nc ne feasible edge mass star
    (by unfold D D₀ E w r; linarith only [b]) nw smallD smallE
  have h := eq_of_cost hr hμ dz.le
  have g : W = R := by
    funext a b
    apply mul_right_cancel₀ (mul_pos (hμ a) (hμ b)).ne'
    rw [balance]
    change R a b * (r a * r b) = _
    rw [h]
  have hR := (eq_of_energy pos hy ez).trans g
  have zero (a b) : H a b * log (H a b / R a b) = 0 := by
    rw [hR]
    by_cases z : R a b = 0
    · simp [z]
    · simp [z]
  simp only [zero,Finset.sum_const_zero,mul_zero,zero_sub,Left.nonneg_neg_iff] at feasible
  apply eq_of_cost hp hq
  rw [cost_total _ _ np nq]
  linarith only [feasible]

end Response.Regular

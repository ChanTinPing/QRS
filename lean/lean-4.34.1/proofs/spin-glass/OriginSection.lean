module

public import BoundaryTail
@[expose] public section

/-!
# Single-coordinate sections of the origin convergence event

At any one coupling value, convergence is equivalent to vanishing of
a linear combination of the original one-spin and three-spin means.
Knowing convergence at two distinct coupling values therefore suffices
for the entire section, including the case of an unused coordinate.
-/

namespace OriginSection
open Filter MeasureTheory Real ChainBoundary BoundaryGap InfiniteExterior SpinReweight
  WeakUniqueness
open scoped Topology
noncomputable section

def C (β σ : ℝ) (j : Selection) : Set Ω :=
  {ω | Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)}

theorem measurable (β σ : ℝ) (j : Selection) : MeasurableSet (C β σ j) :=
  measurableSet_tendsto (𝓝 0) (fun n =>
    (measurable_difference β σ (j n)).comp
      (measurable_project (BoundaryGap.size n) (left j n) σ))

private def m (β σ : ℝ) (j : Selection) (ω : Ω) (w : List ℤ) (n : ℕ) :=
  moment β σ (left j n) (project (BoundaryGap.size n) (left j n) σ ω) 1 w

private theorem single (β σ : ℝ) (j : Selection) (ω : Ω) (n : ℕ) :
    contrast project β σ j n ω = 2 * m β σ j ω [0] n := by
  have he (x : SpinChain.Spin (BoundaryGap.size n)) :
      word (left j n) x [0] = vec x (j n) := by
    simp [word, bit, left, vec]
  have hs : (fun _ : Fin (BoundaryGap.size n) => (-1 : ℝ)) =
      -(fun _ => (1 : ℝ)) := rfl
  simp only [contrast, originMag, m, moment, he, hs, flip_mag]
  unfold mag
  ring

private theorem origin_iff (β σ : ℝ) (j : Selection) (ω : Ω) :
    ω ∈ C β σ j ↔ Tendsto (m β σ j ω [0]) atTop (𝓝 0) := by
  change Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0) ↔ _
  simp only [single]
  constructor
  · intro h
    simpa using h.div_const 2
  · intro h
    simpa using h.const_mul 2

private theorem factor_iff {r : ℝ} {f g k : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (he : ∀ᶠ n in atTop, f n * (A r + B r * g n) = k n) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto k atTop (𝓝 0) := by
  have h (n : ℕ) : |B r * g n| ≤ |B r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg n)
  constructor
  · intro hf
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hh : Tendsto (fun n => |f n| * (|A r| + |B r|)) atTop (𝓝 0) := by
      simpa using hf.abs.mul_const (|A r| + |B r|)
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [he] with n hn
    rw [Function.comp_apply, ← hn, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl (h n))) (abs_nonneg _)
  · intro hk
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hh : Tendsto (fun n => |k n| / (A r - |B r|)) atTop (𝓝 0) := by
      simpa using hk.abs.div_const (A r - |B r|)
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [he] with n hn
    rw [← hn, abs_mul, le_div_iff₀ (positive r)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact le_trans (by linarith [(abs_le.mp (h n)).1] :
      A r - |B r| ≤ A r + B r * g n) (le_abs_self _)

private theorem update_iff {β σ : ℝ} {j : Selection} (hj : Middle j)
    (ω : Ω) (e : ℤ × ℤ) (a : ℝ) :
    let r := BoundaryTail.shift β σ ω e a
    Function.update ω e a ∈ C β σ j ↔
      Tendsto (fun n => A r * m β σ j ω [0] n +
        B r * m β σ j ω [e.1,e.2,0] n) atTop (𝓝 0) := by
  intro r
  rw [origin_iff]
  refine factor_iff (r := r) (g := m β σ j ω [e.1,e.2])
    (fun _ => moment_abs _ _ _ _ _ _) ?_
  obtain ⟨n₁, h₁⟩ := exhaust hj e.1
  obtain ⟨n₂, h₂⟩ := exhaust hj e.2
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂] with n hn₁ hn₂
  have hi := h₁ n hn₁
  have hk := h₂ n hn₂
  have he : (project (BoundaryGap.size n) (left j n) σ ω).2 =
      (project (BoundaryGap.size n) (left j n) σ (Function.update ω e a)).2 :=
    exterior_eq (e := e) hi.1 hk.2 (fun p hp => (Function.update_of_ne hp a ω).symm)
  exact moment_reweight he (BoundaryTail.energy_change hi hk β σ ω a) [0] 1

private theorem degenerate {β σ : ℝ} {x : Ω} {e : ℤ × ℤ} {b : ℝ}
    (hb : x e ≠ b) (hz : B (BoundaryTail.shift β σ x e b) = 0) (a : ℝ) :
    B (BoundaryTail.shift β σ x e a) = 0 := by
  have hzero : BoundaryTail.shift β σ x e b = 0 := by
    unfold B at hz
    have he := Real.exp_injective (show exp (BoundaryTail.shift β σ x e b) =
        exp (-BoundaryTail.shift β σ x e b) by linarith)
    linarith
  have hzero' : BoundaryTail.shift β σ x e a = 0 := by
    unfold BoundaryTail.shift at hzero ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hzero
      rw [(mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hb.symm), zero_mul]
    · rfl
  simp [hzero', B]

/-- Two points in a section force the entire section to be contained
in C. This holds without an exceptional set of fixed backgrounds. -/
theorem dichotomy {β σ : ℝ} {j : Selection} (hj : Middle j) :
    ∀ x y : Ω, ∀ i, (∀ k, k ≠ i → x k = y k) → x i ≠ y i →
      x ∈ C β σ j → y ∈ C β σ j → ∀ a : ℝ, Function.update x i a ∈ C β σ j := by
  intro x y i he hneq hx hy a
  have hy' : Function.update x i (y i) ∈ C β σ j := by
    have h : Function.update x i (y i) = y := by
      funext k
      by_cases hk : k = i
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hk, he k hk]
    exact h.symm ▸ hy
  let r := BoundaryTail.shift β σ x i
  let f := m β σ j x [0]
  let g := m β σ j x [i.1,i.2,0]
  have hf : Tendsto f atTop (𝓝 0) := (origin_iff _ _ _ _).mp hx
  have ha (b : ℝ) : Tendsto (fun n => A (r b) * f n) atTop (𝓝 0) := by
    simpa using hf.const_mul (A (r b))
  have hcomb : Tendsto (fun n => A (r (y i)) * f n + B (r (y i)) * g n) atTop (𝓝 0) :=
    (update_iff hj x i (y i)).mp hy'
  have ht : Tendsto (fun n => B (r (y i)) * g n) atTop (𝓝 0) := by
    simpa only [add_sub_cancel_left, sub_self] using hcomb.sub (ha (y i))
  have ht' : Tendsto (fun n => B (r a) * g n) atTop (𝓝 0) := by
    by_cases h : B (r (y i)) = 0
    · have h' : B (r a) = 0 := degenerate hneq h a
      simp only [h', zero_mul]
      exact tendsto_const_nhds
    · have hg : Tendsto g atTop (𝓝 0) := by
        simpa only [mul_div_cancel_left₀ _ h, zero_div] using ht.div_const (B (r (y i)))
      simpa using hg.const_mul (B (r a))
  apply (update_iff hj x i a).mpr
  have hh : Tendsto (fun n => A (r a) * f n + B (r a) * g n) atTop (𝓝 0) := by
    simpa only [add_zero] using (ha a).add ht'
  exact hh

end

end OriginSection

module

public import Response.ER.Parameters
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Probe
variable {X J C : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
    (μ : Law X)

theorem step_bound {x d a : ℝ} {p q : ℕ} (hx : 1 ≤ x)
    (hd : 0 ≤ d) (hdx : d ≤ x) (ha : 0 ≤ a) :
    d^2 * (x^(p+2))⁻¹ * (a * (x^q)⁻¹) ≤ a * (x^(p+q))⁻¹ := by
  have hx' : 0 < x := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hdx 2) (by positivity)) (by positivity))
  apply le_of_eq
  rw [pow_add x p 2,pow_add x p q]
  field_simp

theorem relax {x : ℝ} (hx : 1 ≤ x) {p q : ℕ} (h : p ≤ q) :
    (x^q)⁻¹ ≤ (x^p)⁻¹ := by
  have hx' : 0 < x := by linarith
  simpa only [one_div] using one_div_le_one_div_of_le
    (by positivity : 0 < x^p) (pow_le_pow_right₀ hx h)

theorem three_colours {t : ℕ} {x : ℝ} (hx : 18 ≤ x) (ht : (t:ℝ) = x^480)
    (hl : log (4*t) ≤ x) (hj : (Fintype.card J:ℝ) ≤ x) :
    Mass μ J C t 3 (exp (-x)) (4*(x^498)⁻¹) := by
  let S := exp (-x)/9
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : 0 ≤ S := by unfold S; positivity
  have hd : 0 ≤ (Fintype.card J:ℝ) := by positivity
  have hr1 : Ready J Unit t S (x^238)⁻¹ :=
    ready (p := 0) hx ht hl (by decide) hj (by simp) le_rfl
  have h1 : Mass μ J C t 1 S (x^236)⁻¹ := by
    apply improve (layer_one μ hr1)
    simpa using step_bound (p := 236) (q := 0) hx1 hd hj (zero_le_one : (0:ℝ) ≤ 1)
  let Y := Fin ⌈x^240⌉₊
  obtain ⟨hy,hy1,hy2⟩ := width (p := 240) hx1
  let : Nonempty Y := ⟨⟨0,hy⟩⟩
  have hr2 : Ready J Y t (3*S) (x^118)⁻¹ :=
    ready (p := 240) hx ht hl (by decide) hj hy2 (show S ≤ 3*S by linarith)
  have h2 : Mass μ J C t 2 (3*S) (2*(x^352)⁻¹) := by
    apply improve (layer_two μ hr2 hs (by positivity) h1)
    have hr : rate J Y ≤ (x^236)⁻¹ :=
      (rate_le (p := 239) hx1 hj hy1).trans (relax hx1 (by decide))
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (step_bound (p := 116) (q := 236) hx1 hd hj (by norm_num : (0:ℝ) ≤ 2))
  let W := Fin ⌈x^180⌉₊
  obtain ⟨hw,hw1,hw2⟩ := width (p := 180) hx1
  let : Nonempty W := ⟨⟨0,hw⟩⟩
  have hr3 : Ready J W t (9*S) (x^148)⁻¹ :=
    ready (p := 180) hx ht hl (by decide) hj hw2 (show S ≤ 9*S by linarith)
  rw [show exp (-x) = 9*S by unfold S; ring]
  apply improve (layer_three μ hr3 hs (by positivity) (by positivity) h1 h2)
  have hw' : rate J W ≤ (x^179)⁻¹ := rate_le (p := 179) hx1 hj hw1
  have hg : rate J W * ((x^236)⁻¹ + rate J W) ≤ 2*(x^352)⁻¹ := by
    calc
      _ ≤ (x^179)⁻¹ * (2 * (x^179)⁻¹) :=
        mul_le_mul hw' (by linarith [relax (p := 179) (q := 236) hx1 (by decide)])
          (by unfold rate; positivity) (by positivity)
      _ = 2 * (x^358)⁻¹ := by rw [show 358=179+179 by decide,pow_add,mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (relax hx1 (by decide)) (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (step_bound (p := 146) (q := 352) hx1 hd hj (by norm_num : (0:ℝ) ≤ 4))
end Response.ER.Probe

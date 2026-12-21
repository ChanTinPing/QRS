module

public import Response.Regular.SoftLines
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem hard_gauge_floor {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (b : Bool) : t/2*x ≤ gauge t x y true b := by
  cases b with
  | true =>
    unfold gauge
    have n : 0 ≤ 1-t := by linarith
    linarith only [mul_nonneg n (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),mul_nonneg ht hy]
  | false =>
    obtain ⟨l,r⟩ := tilt_range ht hx hy
    have v : 0 < tilt t x y := by linarith
    rw [gauge,le_div_iff₀ v,mul_right_comm]
    exact mul_le_of_le_one_left hx (by nlinarith [mul_le_mul_of_nonneg_left r ht])

variable {C : Type*} [Fintype C] {H J : Labels C → Labels C → ℝ}
variable {t : ℝ} {μ : Labels C → ℝ}

theorem raw_profile (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/2)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (a : Labels C) (pos : tinyRow H a = false → 0 < out H a) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    let y := fun b => J a b * out H b
    let P := softCut (Fintype.card C)
    (∀ b, 0 ≤ m b) ∧
    (tinyRow H a = true → ∀ b, m b = y b) ∧
    (hardPair a = false → ∀ b, y b/2 ≤ m b ∨ hardPair b = false) ∧
    (hardPair a = false → ∀ b, m b ≤ 2*y b + if hardPair b then 0 else P) ∧
    (hardPair a = true → tinyRow H a = false →
      (t/2 ≤ ∑ b, m b) ∧ ∀ b, m b ≤ H a b / out H a + y b) := by
  intro m y P
  have g := capped_budget ht hb s.sym s.js c
  have n (b) : 0 ≤ m b :=
    mul_nonneg (mul_nonneg (s.jp a b) (s.mp b).le) (budget_nonneg s g a b)
  have yn (b) : 0 ≤ y b := mul_nonneg (s.jp a b) (out_nn s.hx b)
  have pn : 0 ≤ P := by
    by_cases h : 1 ≤ (Fintype.card C:ℝ)
    · unfold P softCut
      exact div_nonneg (by positivity) (sub_nonneg.mpr h)
    · have z : Fintype.card C = 0 := by
        by_contra u
        exact h (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr u))
      simp [P,softCut,z]
  have e (b) : productTable J (out H) a b = out H a*y b := by unfold productTable y; ring
  have w (b) := raw_row (rare:=tinyRow H) s g a b pos
  have sm (b) (u : hardPair a = false) (v : hardPair b = true) :
      y b/2 ≤ m b ∧ m b ≤ 2*y b := by
    unfold m
    rw [w]
    split
    · change y b/2 ≤ y b ∧ y b ≤ 2*y b
      constructor <;> linarith [yn b]
    next r =>
      have j := pos (Bool.eq_false_iff.mpr r)
      simp only [cappedTable,cappedGauge,u,v,Bool.false_or,↓reduceIte,gauge,e]
      rw [le_div_iff₀ j,div_le_iff₀ j]
      obtain ⟨l,h⟩ := tilt_range ht.le (s.hx a b) (mul_nonneg j.le (yn b))
      have l' := mul_le_mul_of_nonneg_left (show 1/2 ≤ tilt t (H a b) (out H a*y b) by linarith only [l,hb]) (mul_nonneg j.le (yn b))
      have h' := mul_le_mul_of_nonneg_left (show tilt t (H a b) (out H a*y b) ≤ 2 by linarith only [h,hb]) (mul_nonneg j.le (yn b))
      constructor <;> linarith only [l',h']
  refine ⟨n,fun r b => by unfold m; rw [w,ite_eq_left r],?_,?_,?_⟩
  · intro u b
    by_cases v : hardPair b = true
    · exact Or.inl (sm b u v).1
    · exact Or.inr (Bool.eq_false_iff.mpr v)
  · intro u b
    by_cases v : hardPair b = true
    · rw [ite_eq_left v,add_zero]; exact (sm b u v).2
    rw [ite_eq_right v]
    unfold m
    rw [w]
    split
    · change y b ≤ 2*y b+P
      linarith [yn b]
    next r =>
      have j := pos (Bool.eq_false_iff.mpr r)
      have x := c a b
      have z := capped_range x.input x.reference (mul_nonneg j.le pn)
        (mul_nonneg (out_nn s.hx b) pn) x.product
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) (yn b)))
      rw [div_le_iff₀ j,mul_comm P]
      simp only [cappedTable,cappedGauge,u,Bool.eq_false_iff.mpr v,Bool.false_or]
      exact z.2
  · intro u r
    have j := pos r
    have h (b) : m b = cappedTable H J t a b / out H a := by unfold m; rw [w,r]; simp
    constructor
    · simp_rw [h,div_eq_mul_inv]
      rw [← Finset.sum_mul,← div_eq_mul_inv _ (out H a),le_div_iff₀ j]
      unfold out
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      simp only [cappedTable,cappedGauge,u,Bool.true_or,↓reduceIte]
      exact hard_gauge_floor ht.le hb (s.hx a b) (c a b).reference _
    · intro b
      have l := g.gain a b
      have o := g.nonneg b a
      have p := mul_nonneg (div_nonneg ht.le (by norm_num : (0:ℝ)≤3))
        (sq_nonneg (√(H a b)-√(productTable J (out H) a b)))
      have l' : cappedTable H J t a b ≤ H a b + productTable J (out H) a b :=
        by linarith only [l,o,p]
      rw [h,div_le_iff₀ j,add_mul,div_mul_cancel₀ _ j.ne']
      rw [e,mul_comm] at l'
      exact l'

end Response.Regular

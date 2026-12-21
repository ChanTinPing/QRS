module

public import Response.Cube.PathSum
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Spine

/-- A dominating workload indexed by the potential visited events.
Level zero pays for the root row. One event can open three rows and
each positive test in such a row adds three labels. -/
structure Charges (X : Space) (d : ℕ) (t : ℝ) where
  P : ∀ k, Code d k → Spine
  built : ∀ k i, Built d k (P k i)
  visit : ∀ k, Code d k → Set X.Ω
  mark : ∀ k, Code d k → Fin 3 → Fin d → Set X.Ω
  vm : ∀ k i, MeasurableSet (visit k i)
  mm : ∀ k i a b, MeasurableSet (mark k i a b)
  cover : ∀ k i, X.μ.real (visit k i) ≤ (P k i).X.μ.real ((P k i).below t)
  fresh : ∀ k i a b, X.μ.real (mark k i a b) ≤ X.μ.real (visit k i) * t^3

variable {X : Space} {d : ℕ} {t : ℝ}

def bit {α : Type} (E : Set α) := E.indicator (1 : α → ℝ)

def chargeAt (F : Charges X d t) (k : ℕ) (i : Code d k) (x : X.Ω) :=
  3 * (bit (F.visit k i) x + ∑ a, ∑ b, bit (F.mark k i a b) x)

def load (F : Charges X d t) (L : ℕ) (x : X.Ω) :=
  1 + ∑ k ∈ Finset.range L, ∑ i : Code d k, chargeAt F k i x

theorem bit_int {E : Set X.Ω} (h : MeasurableSet E) : Integrable (bit E) X.μ :=
  (integrable_const _).indicator h

theorem bit_nn {α : Type} (E : Set α) (x : α) : 0 ≤ bit E x :=
  indicator_nonneg (fun _ _ => by exact zero_le_one) _

theorem charge_int (F : Charges X d t) (k : ℕ) (i : Code d k) :
    Integrable (chargeAt F k i) X.μ :=
  ((bit_int (X:=X) (F.vm k i)).add (integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => bit_int (X:=X) (F.mm k i a b))).const_mul _

theorem charge_sum (ht : 0 < t) (F : Charges X d t) (k : ℕ) (i : Code d k) :
    (∫ x, chargeAt F k i x ∂X.μ) ≤
      (3+9*d*t^3)*(F.P k i).X.μ.real ((F.P k i).below t) := by
  have hb := fun a b => bit_int (X:=X) (F.mm k i a b)
  have ha := fun a => integrable_finsetSum Finset.univ fun b _ => hb a b
  unfold chargeAt
  rw [integral_const_mul,integral_add (bit_int (X:=X) (F.vm k i))
    (integrable_finsetSum _ fun a _ => ha a),integral_finsetSum _ fun a _ => ha a]
  have e : (∫ x, bit (F.visit k i) x ∂X.μ) = X.μ.real (F.visit k i) :=
    integral_indicator_one (F.vm k i)
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.cover k i) (by positivity : 0 ≤ 3+9*d*t^3))
  let p := X.μ.real (F.visit k i)
  have l : ∀ a, (∫ x, ∑ b, bit (F.mark k i a b) x ∂X.μ) ≤ d*(p*t^3) := by
    intro a
    rw [integral_finsetSum _ fun b _ => hb a b]
    apply le_trans (Finset.sum_le_sum (fun b _ =>
      (integral_indicator_one (F.mm k i a b)).le.trans (F.fresh k i a b)))
    simp [p]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Finset.sum_le_sum (fun a _ => l a)) _) (by norm_num : (0:ℝ) ≤ 3))
  simp [p]
  apply le_of_eq
  ring

theorem load_nn (F : Charges X d t) (L : ℕ) (x) : 0 ≤ load F L x := by
  apply add_nonneg zero_le_one
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
    (add_nonneg (bit_nn _ _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bit_nn _ _))

theorem load_int (F : Charges X d t) (L : ℕ) : Integrable (load F L) X.μ :=
  (integrable_const _).add (integrable_finsetSum (Finset.range L) fun k _ =>
    integrable_finsetSum _ fun i _ => charge_int F k i)

theorem load_bound (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    (F : Charges X d t) (L : ℕ) :
    (∫ x, load F L x ∂X.μ) ≤ 10*(2+d*t^3)^135 := by
  have ha := fun k => integrable_finsetSum Finset.univ fun i _ => charge_int F k i
  unfold load
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => ha k),
    integral_finsetSum _ fun k _ => ha k]
  have e : (∫ _ : X.Ω, (1:ℝ) ∂X.μ) = 1 := by simp
  rw [e]
  apply le_trans (b := 1 + (3+9*d*t^3)*events d F.P L t)
  · unfold events
    rw [Finset.mul_sum]
    apply add_le_add le_rfl (Finset.sum_le_sum _)
    intro k _
    rw [integral_finsetSum _ fun i _ => charge_int F k i,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => charge_sum ht F k i
  apply le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (all_paths hd ht hi small L F.P F.built)
      (by positivity : 0 ≤ 3+9*d*t^3)) 1)
  have h : 1 ≤ 2+d*t^3 := by linarith [show 0 ≤ (d:ℝ)*t^3 by positivity]
  have e : 3+9*d*t^3 ≤ 9*(2+d*t^3) := by linarith
  apply le_trans (add_le_add (one_le_pow₀ h (n:=135))
    (mul_le_mul_of_nonneg_right e (show 0 ≤ (2+d*t^3)^134 by positivity)))
  rw [mul_assoc (9:ℝ),← pow_succ', ← one_add_mul]
  norm_num

theorem overflow_bound (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    (F G : Charges X d t) (L : ℕ) {B : ℝ} (large : 6 ≤ B)
    (O : Set X.Ω) (excess : ∀ x ∈ O, B-3 ≤ load F L x + load G L x) :
    X.μ.real O ≤ 135*(2+d*t^3)^135/B := by
  have h : O ⊆ {x | B/2 ≤ load F L x + load G L x} := by
    intro x hx
    exact le_trans (by linarith : B/2 ≤ B-3) (excess x hx)
  have nn : 0 ≤ᵐ[X.μ] fun x => load F L x + load G L x :=
    Filter.Eventually.of_forall fun x => add_nonneg (load_nn _ _ x) (load_nn _ _ x)
  have m := mul_meas_ge_le_integral_of_nonneg nn ((load_int F L).add (load_int G L)) (B/2)
  rw [integral_add (load_int F L) (load_int G L)] at m
  have v := (mul_le_mul_of_nonneg_left (measureReal_mono h) (by linarith : 0 ≤ B/2)).trans
    (m.trans (add_le_add (load_bound hd ht hi small F L) (load_bound hd ht hi small G L)))
  rw [le_div_iff₀ (by linarith : 0 < B)]
  have p : (0:ℝ) ≤ (2+d*t^3)^135 := by positivity
  generalize (2+d*t^3)^135 = z at v p ⊢
  linarith

end Response.Cube.Ideal.Spine

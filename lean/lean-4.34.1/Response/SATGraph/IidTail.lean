module

public import Response.SATGraph.Pressure
@[expose] public section

/-!
# Bounded differences on arbitrary finite iid laws

The cost is charged only on the coordinates actually used by the test.
This includes products with zero-probability letters.
-/

open scoped Classical
open Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
variable {B r t : ℝ}

private theorem refresh_inner (μ : Probe.Law X) (i : I) (f : (I → X) → ℝ) :
    avg (iid μ I) f = avg (iid μ I) (fun a => avg μ (fun x => f (Function.update a i x))) := by
  rw [refresh μ i f]
  exact Probe.swap μ _ _

theorem iid_pressure_on (μ : Probe.Law X) (f : (I → X) → ℝ) (S : Finset I)
    (hf : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x ≤ f y + 1)
    (hs : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) (ht : 0 ≤ t) :
    avg (iid μ I) (fun x => exp (t * f x)) ≤
      exp (t * avg (iid μ I) f + (S.card : ℝ) * t^2 / 8) := by
  have : Nonempty X := by
    by_contra! h
    have hx := μ.total
    simp at hx
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    have he : f = fun _ => f (fun _ => x) := funext fun y => hs _ _ (by simp)
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    simp
  | @insert i S hi ih =>
    let g (a : I → X) := avg μ (fun x => f (Function.update a i x))
    have hg : ∀ j a b, (∀ k, k ≠ j → a k = b k) → g a ≤ g b + 1 := by
      intro j a b hab
      have h (x : X) : f (Function.update a i x) ≤ f (Function.update b i x) + 1 := by
        apply hf j
        intro k hk
        by_cases he : k = i
        · subst k; simp
        · simp only [Function.update_of_ne he, hab k hk]
      have hw := Probe.mono μ h
      rw [Probe.add, avg_const] at hw
      exact hw
    have hsg : ∀ a b, (∀ j ∈ S, a j = b j) → g a = g b := by
      intro a b hab
      apply congrArg (avg μ)
      funext x
      apply hs
      intro j hj
      rcases Finset.mem_insert.mp hj with he|he
      · subst j; simp
      · have hn : j ≠ i := fun h => hi (h ▸ he)
        simp only [Function.update_of_ne hn, hab j he]
    have h (a : I → X) : avg μ (fun x => exp (t * f (Function.update a i x))) ≤
        exp (t * g a + t^2/8) := by
      apply one_pressure μ (fun x => f (Function.update a i x)) _ ht
      intro x y
      apply hf i
      intro j hj
      simp only [Function.update_of_ne hj]
    rw [refresh_inner μ i (fun x => exp (t * f x)), refresh_inner μ i f]
    apply (Probe.mono _ h).trans
    simp only [Real.exp_add, Probe.scale_right, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    have hx := mul_le_mul_of_nonneg_right (ih g hg hsg) (exp_pos (t^2/8)).le
    apply hx.trans
    rw [← exp_add, ← exp_add]
    change exp (t * avg (iid μ I) g + (S.card:ℝ) * t^2 / 8 + t^2 / 8) ≤
      exp (t * avg (iid μ I) g + ((S.card:ℝ)+1) * t^2 / 8)
    exact le_of_eq (congrArg Real.exp (by ring))

theorem iid_pressure (μ : Probe.Law X) (f : (I → X) → ℝ)
    (hf : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ B)
    (hB : 0 < B) (ht : 0 ≤ t) :
    avg (iid μ I) (fun x => exp (t * f x)) ≤
      exp (t * avg (iid μ I) f + (Fintype.card I : ℝ) * B^2 * t^2 / 8) := by
  let g (x : I → X) := B⁻¹ * f x
  have hg : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g x ≤ g y + 1 := by
    intro i x y h
    have v := mul_le_mul_of_nonneg_left (abs_le.mp (hf i x y h)).2 (inv_nonneg.mpr hB.le)
    rw [inv_mul_cancel₀ hB.ne'] at v
    unfold g
    linarith
  have hb := iid_pressure_on μ g Finset.univ hg
    (fun x y h => congrArg g (funext fun i => h i (Finset.mem_univ _))) (mul_nonneg ht hB.le)
  have he (u : ℝ) : t*B*(B⁻¹*u) = t*u := by field_simp
  simp only [g, Probe.scale, he, Finset.card_univ] at hb
  apply hb.trans
  exact le_of_eq (congrArg Real.exp (by ring))

theorem iid_tail (μ : Probe.Law X) (f : (I → X) → ℝ)
    (hf : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ B)
    (hB : 0 < B) (hr : 0 ≤ r) (hI : 0 < Fintype.card I) :
    avg (iid μ I) (fun x => if avg (iid μ I) f + r ≤ f x then 1 else 0) ≤
      exp (-(2*r^2) / ((Fintype.card I:ℝ)*B^2)) := by
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by unfold k; exact_mod_cast hI
  let u := avg (iid μ I) f
  let a := 4*r/(k*B^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x) : (if u + r ≤ f x then (1:ℝ) else 0) ≤
      exp (a * f x) * exp (-(a*(u+r))) := by
    rw [← exp_add]
    split
    · rename_i h
      apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left h ha]
    · exact (exp_pos _).le
  apply (Probe.mono (iid μ I) he).trans
  rw [Probe.scale_right]
  apply (mul_le_mul_of_nonneg_right (iid_pressure μ f hf hB ha) (exp_pos _).le).trans
  rw [← exp_add]
  change exp (a*u + k*B^2*a^2/8 + -(a*(u+r))) ≤ exp (-(2*r^2)/(k*B^2))
  exact le_of_eq (congrArg Real.exp (by unfold a; field_simp; ring))

end Response.SATGraph

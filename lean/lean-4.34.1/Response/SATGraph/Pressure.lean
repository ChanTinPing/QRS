module

public import Response.ER.Peel
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Response.SATModel.Clock
@[expose] public section

/-!
# A finite bounded-difference estimate for the product reference law

A single coordinate may be an entire clause. We tensorise the exponential
moment over the reference law, not under the planted law. No independence
of the planted clauses, and no lower bound on their masses, is used.
-/

open scoped Classical BigOperators
open Real Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

private theorem coin_pressure {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) :
    1 - p + p * exp t ≤ exp (p*t + t^2/8) := by
  let z (x : ℝ) := 1-p+p*exp x
  have hz (x : ℝ) : 0 < z x := by
    rcases hp.eq_or_lt with e|h
    · simp [z,← e]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos h (exp_pos _))
  have dz (x : ℝ) : HasDerivAt z (p*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1-p)
  let d (x : ℝ) := p+x/4-p*exp x / z x
  have hd (x : ℝ) : HasDerivAt d (((1-p)-p*exp x)^2 / (4*(z x)^2)) x := by
    have h₁ := ((hasDerivAt_id' x).div_const (4:ℝ)).const_add p
    have h₂ := ((Real.hasDerivAt_exp x).const_mul p).div (dz x) (hz x).ne'
    convert h₁.sub h₂ using 1
    have h := (hz x).ne'
    field_simp
    unfold z
    ring
  have inc : Monotone d :=
    monotone_of_hasDerivAt_nonneg hd (by intro x; exact div_nonneg (sq_nonneg _) (by positivity))
  have d0 : d 0 = 0 := by simp [d,z]
  let F (x : ℝ) := p*x+x^2/8-log (z x)
  have df (x : ℝ) : HasDerivAt F (d x) x := by
    have h₁ := ((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_id' x).pow 2).div_const (8:ℝ))
    convert h₁.sub ((dz x).log (hz x).ne') using 1
    unfold d
    ring
  have incF : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (df x).continuousAt.continuousWithinAt)
      (fun x _ => (df x).hasDerivWithinAt)
    exact fun x hx => d0.symm.le.trans (inc (interior_subset hx))
  have h := incF (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) ht ht
  have h0 : F 0 = 0 := by simp [F,z]
  rw [h0] at h
  exact (Real.log_le_iff_le_exp (hz t)).mp (sub_nonneg.mp h)

variable {X : Type} [Fintype X] [Nonempty X]

theorem one_pressure (μ : Probe.Law X) (f : X → ℝ) (hf : ∀ x y, f x ≤ f y + 1)
    {t : ℝ} (ht : 0 ≤ t) :
    avg μ (fun x => exp (t * f x)) ≤ exp (t * avg μ f + t^2/8) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let u (y : X) := f y - f x
  have hu (y) : 0 ≤ u y := sub_nonneg.mpr (hx y (Finset.mem_univ _))
  have hu' (y) : u y ≤ 1 := sub_le_iff_le_add'.mpr (hf y x)
  let p := avg μ u
  have hp : 0 ≤ p := Probe.nonneg μ hu
  have hp' : p ≤ 1 := (Probe.mono μ (g := fun _ => 1) hu').trans_eq (avg_const μ _)
  have he : avg μ f = f x + p := by
    have h : f = fun y => f x + u y := by funext y; unfold u; ring
    conv_lhs => rw [h]
    rw [Probe.add, avg_const]
  have hb (y) : exp (t * f y) ≤ exp (t * f x) * (1 + u y * (exp t - 1)) := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t)
      (sub_nonneg.mpr (hu' y)) (hu y) (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
    rw [show t*f y = t*f x + u y*t by unfold u; ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  apply (Probe.mono μ hb).trans
  rw [Probe.scale, Probe.add, avg_const, Probe.scale_right, he]
  rw [show t*(f x + p)+t^2/8 = t*f x + (p*t+t^2/8) by ring,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change 1 + p * (exp t - 1) ≤ _
  linarith [coin_pressure hp hp' ht]

/-- Changing at most one entry changes the test by at most one. -/
def Osc {m : ℕ} (f : (Fin m → X) → ℝ) : Prop :=
  ∀ (i : Fin m) x y, (∀ j, j ≠ i → x j = y j) → f x ≤ f y + 1

theorem avg_flat (f : X → ℝ) : avg (uniform X) f = 𝔼 x : X, f x := by
  simp only [avg, uniform, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul]

theorem uniform_cons {m : ℕ} (f : (Fin (m+1) → X) → ℝ) :
    avg (uniform _) f = avg (uniform X) (fun x =>
      avg (uniform (Fin m → X)) (fun u => f (Fin.cons x u))) := by
  simp only [avg_flat]
  exact SATModel.expect_cons f

theorem product_pressure {m : ℕ} (f : (Fin m → X) → ℝ) (hf : Osc f)
    {t : ℝ} (ht : 0 ≤ t) :
    avg (uniform _) (fun x => exp (t * f x)) ≤ exp (t * avg (uniform _) f + m*t^2/8) := by
  induction m with
  | zero =>
    let y : Fin 0 → X := Fin.elim0
    have h : f = fun _ => f y := funext fun z => congrArg f (Subsingleton.elim z y)
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    simp
  | succ m ih =>
    let g (x : X) (u : Fin m → X) := f (Fin.cons x u)
    have hg (x) : Osc (g x) := by
      intro i u v h
      apply hf i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cons_succ]
        exact h j (fun he => hj (congrArg Fin.succ he))
    let F (x : X) := avg (uniform _) (g x)
    have hF (x y) : F x ≤ F y + 1 := by
      have hh (u : Fin m → X) : g x u ≤ g y u + 1 := by
        apply hf 0
        intro j hj
        cases j using Fin.cases with
        | zero => exact False.elim (hj rfl)
        | succ j => simp
      have he := Probe.mono (uniform _) hh
      rw [Probe.add, avg_const] at he
      exact he
    rw [uniform_cons, uniform_cons f]
    apply (Probe.mono (uniform X) fun x => ih (g x) (hg x)).trans
    change avg (uniform X) (fun x => exp (t*F x + (m:ℝ)*t^2/8)) ≤
      exp (t*avg (uniform X) F + (↑(m+1):ℝ)*t^2/8)
    simp only [Real.exp_add, Probe.scale_right, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (one_pressure (uniform X) F hF ht)
      (exp_pos ((m:ℝ)*t^2/8)).le
    apply h.trans
    rw [← exp_add, ← exp_add]
    apply le_of_eq
    congr 1
    ring

end Response.SATGraph

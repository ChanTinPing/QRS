module

public import BookPrivateCavity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral
open scoped BigOperators

variable {E T : Type*} [DecidableEq T]

noncomputable def thinTime (D s : ℝ) : ℝ := (Real.exp (2 * s) - 1) / (2 * D)

noncomputable def Catalog.logRatio (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (D : ℝ) (e : E) (s : ℝ) : ℝ :=
  Real.log (C.survive hit e (thinTime D s)) + s

theorem thinTime_hasDerivAt {D : ℝ} (hD : D ≠ 0) (s : ℝ) :
    HasDerivAt (thinTime D) (Real.exp (2 * s) / D) s := by
  unfold thinTime
  have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  convert (ha.exp.sub_const 1).div_const (2 * D) using 1
  field_simp [hD]


omit [DecidableEq T] in
theorem exp_logRatio (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (D : ℝ) (e : E) (s : ℝ)
    (hp : 0 < C.survive hit e (thinTime D s)) :
    Real.exp (C.logRatio hit D e s) = C.survive hit e (thinTime D s) * Real.exp s := by
  rw [Catalog.logRatio, Real.exp_add, Real.exp_log hp]

omit [DecidableEq T] in
theorem exp_logRatio_pair (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (D : ℝ) (e f : E) (s : ℝ)
    (he : 0 < C.survive hit e (thinTime D s))
    (hf : 0 < C.survive hit f (thinTime D s)) :
    Real.exp (C.logRatio hit D e s + C.logRatio hit D f s) =
      C.survive hit e (thinTime D s) * C.survive hit f (thinTime D s) *
      Real.exp (2 * s) := by
  rw [Real.exp_add, exp_logRatio C hit D e s he, exp_logRatio C hit D f s hf,
    show 2 * s = s + s by ring, Real.exp_add]
  ring

theorem logTime_hit_deriv_local (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) 
    {D : ℝ} (hD : D ≠ 0) (e : E) (a : T) (s : ℝ)
    (h : hit e a =ᶠ[nhds (thinTime D s)] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x))
    (hL : a ∈ C.offers (C.left e a)) (hR : a ∈ C.offers (C.right e a))
    (hL0 : 1 - hit (C.left e a) a (thinTime D s) ≠ 0)
    (hR0 : 1 - hit (C.right e a) a (thinTime D s) ≠ 0)
    (hLpos : 0 < C.survive hit (C.left e a) (thinTime D s))
    (hRpos : 0 < C.survive hit (C.right e a) (thinTime D s)) :
    HasDerivAt (fun s => hit e a (thinTime D s))
      (D⁻¹ * (Real.exp
        (C.logRatio hit D (C.left e a) s + C.logRatio hit D (C.right e a) s)) /
        ((1 - hit (C.left e a) a (thinTime D s)) *
         (1 - hit (C.right e a) a (thinTime D s)))) s := by
  have hd := (paired_hit_deriv_div_local C hit hh e a (thinTime D s) h hL hR hL0 hR0).comp s
    (thinTime_hasDerivAt hD s)
  convert hd using 1
  · rfl
  · rw [exp_logRatio_pair C hit D _ _ s hLpos hRpos]
    ring

/-- The exact heterogeneous log-time cavity equation. Its denominator
accounts separately for the root and both paired-child omissions. -/
theorem logTime_ratio_deriv_local (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a))
    {D : ℝ} (hD : D ≠ 0) (e : E) (s : ℝ)
    (h : ∀ a ∈ C.offers e, hit e a =ᶠ[nhds (thinTime D s)] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x))
    (hmem : ∀ a ∈ C.offers e, a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (hnz : ∀ e a, a ∈ C.offers e → 1 - hit e a (thinTime D s) ≠ 0)
    (hp : ∀ e, 0 < C.survive hit e (thinTime D s)) :
    HasDerivAt (C.logRatio hit D e)
      (1 - D⁻¹ * ∑ a ∈ C.offers e,
        Real.exp (C.logRatio hit D (C.left e a) s + C.logRatio hit D (C.right e a) s) /
          ((1 - hit e a (thinTime D s)) *
           (1 - hit (C.left e a) a (thinTime D s)) *
           (1 - hit (C.right e a) a (thinTime D s)))) s := by
  have hd := ((log_survive_deriv_local C hit hh e (thinTime D s) h (hnz e)).comp s
      (thinTime_hasDerivAt hD s)).add (hasDerivAt_id s)
  convert hd using 1
  · rfl
  · rw [neg_mul, Finset.sum_mul, sub_eq_neg_add, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro a ha
    have hl := (hmem a ha).1
    have hr := (hmem a ha).2
    rw [exp_logRatio_pair C hit D _ _ s (hp _) (hp _),
      survive_eq_mul_omit C hit hl, survive_eq_mul_omit C hit hr]
    field_simp [hD, hnz _ _ ha, hnz _ _ hl, hnz _ _ hr]


theorem logTime_hit_deriv (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (h : C.pairedODE hit)
    {D : ℝ} (hD : D ≠ 0) (e : E) (a : T) (s : ℝ)
    (hL : a ∈ C.offers (C.left e a)) (hR : a ∈ C.offers (C.right e a))
    (hL0 : 1 - hit (C.left e a) a (thinTime D s) ≠ 0)
    (hR0 : 1 - hit (C.right e a) a (thinTime D s) ≠ 0)
    (hLpos : 0 < C.survive hit (C.left e a) (thinTime D s))
    (hRpos : 0 < C.survive hit (C.right e a) (thinTime D s)) :
    HasDerivAt (fun s => hit e a (thinTime D s))
      (D⁻¹ * (Real.exp
        (C.logRatio hit D (C.left e a) s + C.logRatio hit D (C.right e a) s)) /
        ((1 - hit (C.left e a) a (thinTime D s)) *
         (1 - hit (C.right e a) a (thinTime D s)))) s :=
  logTime_hit_deriv_local C hit hh hD e a s (Filter.Eventually.of_forall (h e a))
    hL hR hL0 hR0 hLpos hRpos

/-- The exact heterogeneous log-time cavity equation. Its denominator
accounts separately for the root and both paired-child omissions. -/
theorem logTime_ratio_deriv (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (h : C.pairedODE hit)
    {D : ℝ} (hD : D ≠ 0) (e : E) (s : ℝ)
    (hmem : ∀ a ∈ C.offers e, a ∈ C.offers (C.left e a) ∧ a ∈ C.offers (C.right e a))
    (hnz : ∀ e a, a ∈ C.offers e → 1 - hit e a (thinTime D s) ≠ 0)
    (hp : ∀ e, 0 < C.survive hit e (thinTime D s)) :
    HasDerivAt (C.logRatio hit D e)
      (1 - D⁻¹ * ∑ a ∈ C.offers e,
        Real.exp (C.logRatio hit D (C.left e a) s + C.logRatio hit D (C.right e a) s) /
          ((1 - hit e a (thinTime D s)) *
           (1 - hit (C.left e a) a (thinTime D s)) *
           (1 - hit (C.right e a) a (thinTime D s)))) s :=
  logTime_ratio_deriv_local C hit hh hD e s (fun a _ => Filter.Eventually.of_forall (h e a)) hmem hnz hp

end JSP960.BookPrivateCavity

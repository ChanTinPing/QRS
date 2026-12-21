module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral
open scoped BigOperators

variable {E T : Type*} [DecidableEq T]

structure Catalog where
  offers : E → Finset T
  left : E → T → E
  right : E → T → E

def Catalog.survive (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (e : E) (t : ℝ) : ℝ :=
  ∏ a ∈ C.offers e, (1 - hit e a t)

def Catalog.omit (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (e : E) (p : T) (t : ℝ) : ℝ :=
  ∏ a ∈ (C.offers e).erase p, (1 - hit e a t)

def Catalog.pairedODE (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) : Prop :=
  ∀ e a t, hit e a t = ∫ x in (0 : ℝ)..t,
    C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x

theorem survive_eq_mul_omit (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) {e : E} {a : T} (ha : a ∈ C.offers e) (t : ℝ) :
    C.survive hit e t = (1 - hit e a t) * C.omit hit e a t := by
  unfold Catalog.survive Catalog.omit
  rw [← Finset.mul_prod_erase _ _ ha]

theorem paired_hit_hasDerivAt_local (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a))
    (e : E) (a : T) (t : ℝ)
    (h : hit e a =ᶠ[nhds t] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x)) :
    HasDerivAt (hit e a) (C.omit hit (C.left e a) a t *
      C.omit hit (C.right e a) a t) t := by
  have hc (b : E) : Continuous (C.omit hit b a) := by
    unfold Catalog.omit
    exact continuous_finsetProd _ fun j _ => continuous_const.sub (hh b j)
  have hint := ((hc (C.left e a)).mul (hc (C.right e a))).integral_hasStrictDerivAt 0 t
  exact h.hasDerivAt_iff.mpr hint.hasDerivAt

theorem paired_hit_deriv_div_local (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (e : E) (a : T) (t : ℝ)
    (h : hit e a =ᶠ[nhds t] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x))
    (hL : a ∈ C.offers (C.left e a)) (hR : a ∈ C.offers (C.right e a))
    (hL0 : 1 - hit (C.left e a) a t ≠ 0) (hR0 : 1 - hit (C.right e a) a t ≠ 0) :
    HasDerivAt (hit e a)
      (C.survive hit (C.left e a) t * C.survive hit (C.right e a) t /
       ((1 - hit (C.left e a) a t) * (1 - hit (C.right e a) a t))) t := by
  rw [survive_eq_mul_omit C hit hL, survive_eq_mul_omit C hit hR, mul_mul_mul_comm,
    mul_div_cancel_left₀ _ (mul_ne_zero hL0 hR0)]
  exact paired_hit_hasDerivAt_local C hit hh e a t h

theorem log_survive_deriv_local (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (e : E) (t : ℝ)
    (h : ∀ a ∈ C.offers e, hit e a =ᶠ[nhds t] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x)) (hp : ∀ a ∈ C.offers e, 1 - hit e a t ≠ 0) :
    HasDerivAt (fun t => Real.log (C.survive hit e t))
      (- ∑ a ∈ C.offers e, C.omit hit (C.left e a) a t *
        C.omit hit (C.right e a) a t / (1 - hit e a t)) t := by
  have hEq : (fun x => Real.log (C.survive hit e x)) =ᶠ[nhds t]
      (fun x => ∑ a ∈ C.offers e, Real.log (1 - hit e a x)) := by
    have he : ∀ a ∈ C.offers e, ∀ᶠ x in nhds t, 1 - hit e a x ≠ 0 := by
      intro a ha
      exact (continuous_const.sub (hh e a)).continuousAt.eventually_ne (hp a ha)
    filter_upwards [(Filter.eventually_all_finset _).2 he] with x hx
    exact Real.log_prod hx
  apply hEq.hasDerivAt_iff.mpr
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro a ha
  have hd := (hasDerivAt_const t (1 : ℝ)).sub (paired_hit_hasDerivAt_local C hit hh e a t (h a ha))
  convert (Real.hasDerivAt_log (hp a ha)).comp t hd using 1
  all_goals first | rfl | (simp only [zero_sub, div_eq_mul_inv]; ring)


/-- The physical clock is supported on [0,1]; only local equality is
needed to differentiate its recurrence at interior points. -/
def Catalog.pairedOnUnit (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) : Prop :=
  ∀ e a t, t ∈ Set.Icc (0 : ℝ) 1 → hit e a t = ∫ x in (0 : ℝ)..t,
    C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x

theorem pairedOnUnit.eventually_eq {C : Catalog (E := E) (T := T)} {hit : E → T → ℝ → ℝ}
    (h : C.pairedOnUnit hit) (e : E) (a : T) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    hit e a =ᶠ[nhds t] (fun t => ∫ x in (0 : ℝ)..t,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact h e a x ⟨hx.1.le, hx.2.le⟩

theorem paired_hit_hasDerivAt (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a))
    (h : C.pairedODE hit) (e : E) (a : T) (t : ℝ) :
    HasDerivAt (hit e a) (C.omit hit (C.left e a) a t *
      C.omit hit (C.right e a) a t) t :=
  paired_hit_hasDerivAt_local C hit hh e a t (Filter.Eventually.of_forall (h e a))

theorem paired_hit_deriv_div (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (h : C.pairedODE hit)
    (e : E) (a : T) (t : ℝ)
    (hL : a ∈ C.offers (C.left e a)) (hR : a ∈ C.offers (C.right e a))
    (hL0 : 1 - hit (C.left e a) a t ≠ 0) (hR0 : 1 - hit (C.right e a) a t ≠ 0) :
    HasDerivAt (hit e a)
      (C.survive hit (C.left e a) t * C.survive hit (C.right e a) t /
       ((1 - hit (C.left e a) a t) * (1 - hit (C.right e a) a t))) t :=
  paired_hit_deriv_div_local C hit hh e a t (Filter.Eventually.of_forall (h e a)) hL hR hL0 hR0

theorem log_survive_deriv (C : Catalog (E := E) (T := T))
    (hit : E → T → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a)) (h : C.pairedODE hit)
    (e : E) (t : ℝ) (hp : ∀ a ∈ C.offers e, 1 - hit e a t ≠ 0) :
    HasDerivAt (fun t => Real.log (C.survive hit e t))
      (- ∑ a ∈ C.offers e, C.omit hit (C.left e a) a t *
        C.omit hit (C.right e a) a t / (1 - hit e a t)) t :=
  log_survive_deriv_local C hit hh e t (fun a _ => Filter.Eventually.of_forall (h e a)) hp


end JSP960.BookPrivateCavity

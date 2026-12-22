module

public import CriticalQueryPredictableHellinger
public import CriticalQueryFixedSampleKL
@[expose] public section

/-!
# Finite KL chain rule for the actual-to-iid bit comparison
The convention at a zero source atom is exact. The target law is strictly
positive, as for an iid Bernoulli vector with its parameter in (0,1).
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def KL (p q : FiniteLaw α) : ℝ := ∑ x, xlog (p.mass x) (q.mass x)

theorem xlog_product {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    xlog (a*c) (b*d) = c*xlog a b + a*xlog c d := by
  by_cases h1 : a = 0
  · simp [h1,xlog]
  by_cases h2 : c = 0
  · simp [h2,xlog]
  have hz1 : a/b ≠ 0 := div_ne_zero h1 hb.ne'
  have hz2 : c/d ≠ 0 := div_ne_zero h2 hd.ne'
  simp only [xlog, ite_eq_right h1, ite_eq_right h2, ite_eq_right (mul_ne_zero h1 h2)]
  rw [← div_mul_div_comm, Real.log_mul hz1 hz2]
  ring

/-- Exact chain rule; the inner entropy is averaged under the source, not
the target, marginal. No independence of the next observation is assumed. -/
theorem KL_join (p q : FiniteLaw α) (K L : α → FiniteLaw β)
    (hq : ∀ a, 0 < q.mass a) (hL : ∀ a b, 0 < (L a).mass b) :
    KL (join p K) (join q L) = KL p q + ∑ x, p.mass x * KL (K x) (L x) := by
  rw [KL,Fintype.sum_prod_type,KL, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hx (y : β) := xlog_product (a := p.mass x) (c := (K x).mass y) (hq x) (hL x y)
  simp only [join,hx,sum_add_distrib, ← sum_mul, ← mul_sum, (K x).total,one_mul,KL]

theorem twice_aff_le_xlog (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    2*a - 2*(√a*√b) ≤ xlog a b := by
  by_cases hz : a = 0
  · simp [hz,xlog]
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have hsqa : 0 < √a := Real.sqrt_pos.mpr hapos
  have hsqb : 0 < √b := Real.sqrt_pos.mpr hb
  have hRatio : (√b/√a)^2 = b/a := by
    rw [div_pow,Real.sq_sqrt ha,Real.sq_sqrt hb.le]
  have hLog : Real.log (a/b) = -2*Real.log (√b/√a) := by
    rw [← inv_div b a,Real.log_inv,← hRatio,Real.log_pow]
    push_cast
    ring
  have hcross : a * (√b/√a) = √a*√b := by
    rw [← mul_div_assoc, div_eq_iff hsqa.ne']
    nlinarith [Real.sq_sqrt ha]
  have h := Real.log_le_sub_one_of_pos (div_pos hsqb hsqa)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)
  rw [xlog,ite_eq_right hz,hLog]
  nlinarith

/-- H² ≤ KL for normalized finite laws, including silent source atoms. -/
theorem hsq_le_KL (p q : FiniteLaw α) (hq : ∀ a, 0 < q.mass a) :
    hsq p q ≤ KL p q := by
  rw [hsq_aff, aff, KL]
  have h := sum_le_sum (s := (univ : Finset α))
    (fun a _ => twice_aff_le_xlog (p.mass a) (q.mass a) (p.nonneg a) (hq a))
  simpa only [sum_sub_distrib, ← mul_sum, p.total,mul_one] using h

def expectedLocalKL (K L : List α → FiniteLaw α) : List α → ℕ → ℝ
  | _,0 => 0
  | h,n+1 => KL (K h) (L h) +
      ∑ x, (K h).mass x * expectedLocalKL K L (x::h) n

theorem positive_pathLaw (L : List α → FiniteLaw α) (hL : ∀ h a, 0 < (L h).mass a)
    (h : List α) (n : ℕ) (w : Path α n) :
    0 < (pathLaw L h n).mass w := by
  induction n generalizing h with
  | zero => exact zero_lt_one
  | succ n ih =>
    change 0 < (L h).mass w.1 * (pathLaw L (w.1::h) n).mass w.2
    exact mul_pos (hL h w.1) (ih (w.1::h) w.2)

theorem KL_pathLaw (K L : List α → FiniteLaw α) (hL : ∀ h a, 0 < (L h).mass a)
    (h : List α) (n : ℕ) :
    KL (pathLaw K h n) (pathLaw L h n) = expectedLocalKL K L h n := by
  induction n generalizing h with
  | zero => simp [pathLaw,KL,nilLaw,expectedLocalKL,xlog]
  | succ n ih =>
    change KL (join (K h) (fun x => pathLaw K (x::h) n))
      (join (L h) (fun x => pathLaw L (x::h) n)) = _
    rw [KL_join _ _ _ _ (hL h) (fun x w => positive_pathLaw L hL (x::h) n w)]
    simp only [ih,expectedLocalKL]

theorem pathLaw_eventTV_of_expectedKL (K L : List α → FiniteLaw α)
    (hL : ∀ h a, 0 < (L h).mass a) (h : List α) (n : ℕ) :
    EventTVBound (pathLaw K h n).mass (pathLaw L h n).mass
      (√(expectedLocalKL K L h n)) := by
  intro s
  apply (eventTVBound_hsq (pathLaw K h n) (pathLaw L h n) s).trans
  apply Real.sqrt_le_sqrt
  rw [← KL_pathLaw K L hL h n]
  exact hsq_le_KL _ _ (positive_pathLaw L hL h n)

#print axioms KL_join
#print axioms pathLaw_eventTV_of_expectedKL
end
end JSP960.CriticalQuery.Predictable


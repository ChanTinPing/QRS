module

public import CriticalQueryAdaptiveRootDomination
public import CriticalQueryEagerPrivateReplay
@[expose] public section

/-!
# Adaptive root-only density comparison
Changing the unseen-root law must not pay a factor per ordinary queried
site. This finite pointwise comparison pays a factor only for each root
actually launched, also on stopped histories and conditional auxiliary
thinnings. A capped path may then be bounded by all certificates in the
iid-root/private-proposal forest.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

def rootChargeCount (root : List X→Bool) : (n : ℕ)→List X→Path X n→ℕ
  | 0,_,_ => 0
  | n+1,h,w => (if root h then 1 else 0)+rootChargeCount root n (w.1::h) w.2

theorem root_only_path_domination
    (K L : List X→FiniteLaw X) (root : List X→Bool) (a : ℝ) (ha : 0≤a)
    (h : ∀ hs x, (K hs).mass x≤(if root hs then a else 1)*(L hs).mass x)
    (n : ℕ) (hs : List X) (w : Path X n) :
    (pathLaw K hs n).mass w≤a^(rootChargeCount root n hs w)*(pathLaw L hs n).mass w := by
  induction n generalizing hs with
  | zero => simp [rootChargeCount,pathLaw,nilLaw]
  | succ n ih =>
    change (K hs).mass w.1*(pathLaw K (w.1::hs) n).mass w.2 ≤
      a^((if root hs then 1 else 0)+rootChargeCount root n (w.1::hs) w.2)*
        ((L hs).mass w.1*(pathLaw L (w.1::hs) n).mass w.2)
    have hA : 0≤(if root hs then a else 1)*(L hs).mass w.1 :=
      mul_nonneg (ite_nonneg ha zero_le_one) ((L hs).nonneg _)
    have hh := mul_le_mul (h hs w.1) (ih (w.1::hs) w.2)
      ((pathLaw K (w.1::hs) n).nonneg _) hA
    exact hh.trans_eq (by cases hr : root hs <;> simp [pow_add] <;> ring)

/-- The honest path's capped expected certificate weight is bounded against
the reference with a uniform density factor. Root cap is tested on the
whole path; no restriction placed on ordinary steps can add a charge. -/
theorem root_only_capped_expectation
    (K L : List X→FiniteLaw X) (root : List X→Bool) (a : ℝ) (ha : 1≤a)
    (h : ∀ hs x, (K hs).mass x≤(if root hs then a else 1)*(L hs).mass x)
    (n J : ℕ) (hs : List X) (f : Path X n→ℝ) (hf : ∀ w, 0≤f w) :
    (∑ w, if rootChargeCount root n hs w≤J then (pathLaw K hs n).mass w*f w else 0) ≤
      a^J*pathMean (pathLaw L hs n) f := by
  unfold pathMean
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  by_cases hw : rootChargeCount root n hs w≤J
  · rw [ite_eq_left hw]
    have hdom := root_only_path_domination K L root a (by linarith) h n hs w
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hw) ((pathLaw L hs n).nonneg w)
    exact (mul_le_mul_of_nonneg_right (hdom.trans hc) (hf w)).trans_eq (by ring)
  · rw [ite_eq_right hw]
    exact mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg ((pathLaw L hs n).nonneg w) (hf w))

#print axioms root_only_path_domination
#print axioms root_only_capped_expectation
end
end JSP960.CriticalQuery.Predictable

module

public import Response.Regular.ReversalEstimate
public import Response.ER.Paired
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem compatible_fit (rev : A → A) (w : E × Bool → A) :
    compatible rev w = fit rev w := by
  rw [indicator,fit]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    funext z
    rcases z with ⟨i,b⟩
    cases b
    · rfl
    · exact (h i).symm
  · intro h i
    exact (congrFun h (i,true)).symm

omit [DecidableEq A] in
theorem empirical_gibbs (p q : Probe.Law A) (supp : ∀ a, 0 < p.w a → 0 < q.w a) :
    Probe.avg p (fun a => log (q.w a)) ≤ -entropy p := by
  have t := entropy_test p.nonneg (q:=fun _ => 1) (fun _ => zero_le_one) q.nonneg
    (fun a h => ⟨zero_lt_one,supp a h⟩) (by simp [p.total,q.total])
  simpa only [Probe.avg,entropy,neg_neg,div_one] using t

omit [DecidableEq E] in
theorem half_entropy_product {u : A → ℝ} (hu : ∀ a, 0 < u a) {q : ℝ} (hq : 0 < q)
    (w : E × Bool → A × A) (l μ : Probe.Law (A × A))
    (ht : Typical (E × Bool) l (histogram w))
    (sym : ∀ a, l.w a.swap = l.w a)
    (rel : ∀ a, 0 < l.w a → μ.w a = u a.1 * u a.2 / q) :
    (∏ i, u (w i).1) ≤ q^Fintype.card E * exp (-(Fintype.card E:ℝ) * entropy l) := by
  have g := empirical_gibbs l μ (fun a ha => by
    rw [rel _ ha]; exact div_pos (mul_pos (hu _) (hu _)) hq)
  let f := fun a : A × A => log (u a.1)
  have sw : (∑ a, l.w a * log (u a.2)) = ∑ a, l.w a * f a := by
    have e := Equiv.sum_comp (Equiv.prodComm A A) (fun a => l.w a * log (u a.2))
    simpa only [prodComm_apply,sym,Prod.snd_swap,f] using e.symm
  have e : Probe.avg l (fun a => log (μ.w a)) = 2 * Probe.avg l f - log q := by
    have a (i) : l.w i * log (μ.w i) =
        l.w i * f i + l.w i * log (u i.2) - l.w i * log q := by
      rcases (l.nonneg i).eq_or_lt with h|h
      · simp [← h]
      rw [rel i h,log_div (mul_pos (hu _) (hu _)).ne' hq.ne',log_mul (hu _).ne' (hu _).ne']
      unfold f
      ring
    simp only [Probe.avg,a,sum_add_distrib,sum_sub_distrib,sw,← sum_mul,l.total,one_mul,two_mul]
  rw [e] at g
  apply (log_le_log_iff (prod_pos (fun _ _ => hu _)) (by positivity)).mp
  rw [Real.log_prod (fun _ _ => (hu _).ne'),log_mul (by positivity) (exp_pos _).ne',
    log_pow,log_exp]
  have z := empirical_sum l w ht f
  rw [Fintype.card_prod,Fintype.card_bool] at z
  push_cast at z
  change (∑ i, f (w i)) ≤ _
  linarith only [z,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]

theorem reversal_lower {u : A → ℝ} (hu : ∀ a, 0 < u a) {q : ℝ} (hq : 0 < q)
    (w : E × Bool → A × A) (l μ : Probe.Law (A × A))
    (ht : Typical (E × Bool) l (histogram w))
    (sym : ∀ a, l.w a.swap = l.w a)
    (rel : ∀ a, 0 < l.w a → μ.w a = u a.1 * u a.2 / q)
    (half : ∃ t, Typical E l t) :
    (∏ i, u (w i).1) ≤ q^Fintype.card E *
      (((Fintype.card E:ℝ)+1)^Fintype.card (A × A) * shuffled w (compatible Prod.swap)) := by
  obtain ⟨t,th⟩ := half
  have b := (match_bounds l Prod.swap Prod.swap_swap sym w ht).2 t th
  have eq : shuffled w (compatible Prod.swap) = matching Prod.swap w := by
    simp only [shuffled,matching,compatible_fit]
  rw [eq]
  exact (half_entropy_product hu hq w l μ ht sym rel).trans
    (mul_le_mul_of_nonneg_left b (by positivity))

end Response.Regular

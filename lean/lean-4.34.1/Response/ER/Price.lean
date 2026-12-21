module

public import Response.ER.Forget
@[expose] public section
open Real Finset Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V D : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype D] [DecidableEq D]
  {m : ℕ}

def penalty (d : ℝ) (p : Probe.Law D) (val : D → ℕ) :=
  -entropy p - ∑ i, p.w i * log (poissonMass d (val i))

omit [Nontrivial V] in
theorem price_bound {d : ℝ} (hd : 0 < d) (w : Slots m → V) (h : V → D) (val : D → ℕ)
    (hw : histogram w = val ∘ h) (p : Probe.Law D) (ht : Typical V p (histogram h)) :
    exp (-(Fintype.card V:ℝ) * penalty d p val) ≤
      ((Fintype.card V:ℝ)+1)^Fintype.card D * price d w h := by
  have he (f : D → ℝ) :
      ∑ i, (histogram h i:ℝ) * f i = ∑ v, f (h v) := by
    simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
      one_mul,zero_mul]
    rw [sum_comm]
    simp
  have hp (i : D) : 0 < poissonMass d (val i) := by unfold poissonMass; positivity
  have hh : (∏ v, poissonMass d (histogram w v)) =
      exp (Fintype.card V * ∑ i, p.w i * log (poissonMass d (val i))) := by
    simp only [hw,Function.comp_apply]
    rw [← exp_log (prod_pos (fun i _ => hp (h i))),
      Real.log_prod (fun i _ => (hp (h i)).ne'),← he (fun i => log (poissonMass d (val i)))]
    unfold Typical at ht
    simp only [ht,mul_sum,mul_assoc]
  rw [price,hh,← mul_assoc,penalty,show -(Fintype.card V:ℝ) *
    (-entropy p - ∑ i, p.w i * log (poissonMass d (val i))) =
    Fintype.card V * entropy p + Fintype.card V * ∑ i, p.w i * log (poissonMass d (val i))
    by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (ways_bounds p ht).1 (exp_pos _).le

omit [Nontrivial V] in
theorem affordable {d : ℝ} (hd : 0 < d) (w : Slots m → V) (h : V → D) (val : D → ℕ)
    (hw : histogram w = val ∘ h) (p : Probe.Law D) (ht : Typical V p (histogram h))
    {s : ℝ} (hs : Fintype.card V * penalty d p val +
      Fintype.card D * log ((Fintype.card V:ℝ)+1) ≤ s) :
    exp (-s) ≤ price d w h := by
  apply le_of_mul_le_mul_left _ (by positivity :
    0 < ((Fintype.card V:ℝ)+1)^Fintype.card D)
  apply le_trans _ (price_bound hd w h val hw p ht)
  rw [← exp_log (by positivity : 0 < ((Fintype.card V:ℝ)+1)^Fintype.card D),
    log_pow,← exp_add,exp_le_exp]
  linarith
end Response.ER.Profile

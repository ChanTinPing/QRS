module

public import PriorCodeChosen
public import FVTerminalOverlap
@[expose] public section

/-!
# Integration by parts and the thermal energy of a code

The derivative in an edge is the variance of its binary bond. Two
configurations of equal bonds contribute zero to that variance.
-/

namespace PriorCode
open MeasureTheory Real SpinChain FiniteField FVTerminal GaussianMeasure
noncomputable section

private theorem odds_diff {m : ℝ → ℝ} {θ : ℝ} (hm : ∀ x, |m x| ≤ 1)
    (ho : Odds m θ) (t : ℝ) :
    HasDerivAt m (θ * (1 - m t ^ 2)) t := by
  let F := fun u => exp (2*θ*(u-t)) * (1 + m t)
  let a := 1 - m t
  have hF : HasDerivAt F (exp (2*θ*(t-t)) * (2*θ*1) * (1+m t)) t :=
    (((hasDerivAt_id' t).sub_const t).const_mul (2*θ)).exp.mul_const _
  have hD : F t + a = 2 := by simp [F,a];ring
  have he (u : ℝ) : m u = (F u - a) / (F u + a) := by
    have hd : 0 < F u + a := by
      have h := abs_le.mp (hm t)
      by_cases h₁ : m t = -1
      · simp [F,a,h₁]
      exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (by linarith [lt_of_le_of_ne h.1 (Ne.symm h₁)]))
        (sub_nonneg.mpr h.2)
    rw [eq_div_iff hd.ne']
    unfold F a
    linarith [ho t u]
  have h := ((hF.sub_const a).div (hF.add_const a) (by rw [hD]; norm_num))
  refine (h.congr_deriv (g' := θ * (1 - m t ^ 2)) ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall he)
  simp only [F,a,sub_self,mul_zero,exp_zero]
  ring

variable {L : ℕ} {β σ : ℝ} {per : Bool} {p : Spin L → ℝ}

def thermal (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (g : Draw L) :=
  Covariance.mean (gibbs per β σ p g) (energy per σ g)

theorem thermal_sum (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (g : Draw L) :
    thermal per β σ p g = ∑ e, alpha per σ e * g e * corr per β σ p e g := by
  unfold thermal corr Covariance.mean
  simp only [energy_expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => by ring

theorem thermal_int (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    Integrable (thermal per β σ p) (std (Edge L)) := by
  simp only [show thermal per β σ p = _ from funext (thermal_sum per β σ p)]
  exact integrable_finsetSum _ (fun _ _ => term_int _ _ (measurable_corr _ _ _ _ _)
    (corr_le hp hn _))

private theorem edge_stein (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (e : Edge L) :
    (∫ g, alpha per σ e * g e * corr per β σ p e g ∂std (Edge L)) =
      β * (alpha per σ e)^2 * (∫ g, loss per β σ p e g ∂std (Edge L)) := by
  by_cases h : e.1 < e.2
  · let a := amplitude per β σ e
    have ha : a = β * alpha per σ e := by simp [a,alpha,amplitude,h]
    have hd (x : Draw L) (t : ℝ) :
        HasDerivAt (fun u => corr per β σ p e (Function.update x e u))
          (a * loss per β σ p e (Function.update x e t)) t :=
      odds_diff (fun u => corr_le hp hn _ _) (edge_odds hp hn per β σ x e h) t
    have hbound (x : Draw L) : |a * loss per β σ p e x| ≤ |a| := by
      obtain ⟨hl,hu⟩ := loss_range (per := per) (β := β) (σ := σ) hp hn e x
      rw [abs_mul,abs_of_nonneg hl]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    have hl : Measurable (fun x => a * loss per β σ p e x) :=
      measurable_const.mul (measurable_const.sub ((measurable_corr _ _ _ _ _).pow_const 2))
    have hh := stein_product_bounded 0 1 e (corr per β σ p e) (fun x => a * loss per β σ p e x)
      hd (measurable_corr _ _ _ _ _) hl (corr_le hp hn _) hbound
    simp only [Pi.zero_apply,sub_zero,NNReal.coe_one,one_mul,integral_const_mul] at hh
    simp only [mul_assoc,integral_const_mul]
    unfold std
    rw [hh,ha]
    ring
  · simp [alpha,amplitude,h]

theorem thermal_identity (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    (∫ g, thermal per β σ p g ∂std (Edge L)) =
      ∑ e, β * (alpha per σ e)^2 * (∫ g, loss per β σ p e g ∂std (Edge L)) := by
  simp only [thermal_sum]
  rw [integral_finsetSum _ (fun _ _ => term_int _ _ (measurable_corr _ _ _ _ _)
    (corr_le hp hn _))]
  exact Finset.sum_congr rfl fun _ _ => edge_stein hp hn _

def small (w : Spin L × Spin L) : ℝ := if |overlap w| < 1/2 then 1 else 0

def Good (p : Spin L → ℝ) : Prop :=
  ∀ x y, p x ≠ 0 → p y ≠ 0 →
    |overlap (x,y)| < 1/2 ∨ ∀ e, bond x e = bond y e

private theorem loss_small (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (hc : Good p)
    (e : Edge L) (g : Draw L) :
    loss per β σ p e g ≤ 2 * pair (gibbs per β σ p g) small := by
  let q := gibbs per β σ p g
  let Q := Covariance.base q q
  have hh : corr per β σ p e g ^ 2 =
      ∑ w : Spin L × Spin L, Q w * (bond w.1 e * bond w.2 e) := by
    unfold corr Covariance.mean
    rw [sq,Finset.sum_mul,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Q Covariance.base q
    ring
  have ht : ∑ w, Q w = 1 :=
    Covariance.base_total (gibbs_total hp hn _) (gibbs_total hp hn _)
  change 1 - corr per β σ p e g ^ 2 ≤ 2 * ∑ w, Q w * small w
  rw [hh,← ht,← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨x,y⟩ _ => ?_
  have hz (s : Spin L) (hs : p s = 0) : q s = 0 := by
    simp [q,gibbs,Covariance.law,Covariance.ray,hs]
  by_cases hx : p x = 0
  · simp [Q,Covariance.base,hz _ hx]
  by_cases hy : p y = 0
  · simp [Q,Covariance.base,hz _ hy]
  dsimp only
  have hQ : 0 ≤ Q (x,y) := Covariance.base_nonneg (gibbs_nonneg hp _) (gibbs_nonneg hp _) _
  rw [← mul_one_sub, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  rcases hc x y hx hy with h|h
  · rw [small,ite_eq_left h]
    have := (abs_le.mp (show |bond x e * bond y e| ≤ 1 by
      rw [abs_mul,bond_abs,bond_abs,one_mul])).1
    linarith
  · rw [h,← sq,← sq_abs,bond_abs,one_pow,sub_self]
    unfold small
    split <;> norm_num

theorem energy_upper (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (hc : Good p) (hb : 0 < β) :
    (∫ g, thermal per β σ p g ∂std (Edge L)) ≤
      2 * β * (∑ e : Edge L, alpha per σ e ^ 2) * SpinChain.expect per β σ p small := by
  rw [thermal_identity hp hn,SpinChain.expect_energy, Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  have hq : Integrable (fun g => pair (gibbs per β σ p g) small) (std (Edge L)) :=
    pair_int (ν := ProbabilityTheory.gaussianReal 0 1) hp hn _
  have hi : Integrable (loss per β σ p e) (std (Edge L)) :=
    loss_int (ν := ProbabilityTheory.gaussianReal 0 1) hp hn _
  have ht := integral_mono hi (hq.const_mul 2) (loss_small hp hn hc e)
  rw [integral_const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ β * (alpha per σ e)^2)).trans_eq ?_
  unfold gibbs
  ring

end
end PriorCode

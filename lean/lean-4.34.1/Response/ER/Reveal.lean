module

public import Response.ER.CavityLaw
public import Response.ER.TiltSum
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Channel
variable {I : Type} [Fintype I] {k : ℕ} {μ : Probe.Law I} {P : I → Letter k}
  {d : ℝ} {U : I → ℝ}

def coeff (k : ℕ) (d : ℝ) := factor k d (invbase k) (1-1.97/(k:ℝ))

theorem Near.reduction (h : Near μ P) (hu : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (hd : 0 ≤ d)
    {y : Fin k → ℝ} (hy : ∀ a, HasSum (fun n => poissonMass d n * run μ n (score P U a)) (y a)) :
    ∑ a, y a ≤ k * coeff k d * ∑ b, input μ P b := by
  have hc : 0 ≤ invbase k := (inv_pos.mpr (base_pos h.size)).le
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast h.size
  have hf : 0 ≤ 1-1.97/(k:ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith))
  have hp : 0 ≤ coeff k d := by unfold coeff factor; positivity
  have he (a : Fin k) : y a ≤ coeff k d * ∑ b, input μ P b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.erase a)) (fun b _ _ => input_nn μ P b)) hp)
    apply hasSum_le _ (hy a) (charged_sum hd hc hf k _)
    intro n
    rw [mul_assoc (poissonMass d n)]
    exact mul_le_mul_of_nonneg_left (h.output hu a n)
      (by unfold poissonMass; positivity)
  have hh := sum_le_sum (s := univ) (fun a _ => he a)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hh

theorem Near.reveal (h : Near μ P) (hu : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (hd : 0 ≤ d)
    (hc : k * coeff k d < 1)
    (hy : ∀ a, HasSum (fun n => poissonMass d n * run μ n (score P U a)) (input μ P a)) :
    ∀ i, 0 < μ.w i → ∀ a, (P i).p a = 0 ∨ (P i).p a = 1 := by
  have he := h.reduction hu hd hy
  have hz : ∑ b, input μ P b ≤ 0 := by
    by_contra! hn
    exact (mul_lt_of_lt_one_left hn hc).not_ge he
  intro i hi a
  have ha := (single_le_sum (f := input μ P) (fun b _ => input_nn μ P b)
    (mem_univ a)).trans hz
  have hi' := (single_le_sum (f := fun j => μ.w j * error (P j) a)
    (fun j _ => mul_nonneg (μ.nonneg j) (sqrt_nonneg _)) (mem_univ i)).trans ha
  rcases ((P i).nn a).eq_or_lt with hh|hp
  · exact .inl hh.symm
  right
  by_contra hn
  have hl := lt_of_le_of_ne ((P i).le a) hn
  exact (mul_pos hi (Real.sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hl)))).not_ge hi'
end Response.ER.Channel

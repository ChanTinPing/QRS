module

public import TrueFourCycleEffectiveProxyForecastPathDistinct
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem effective_proxy_forecast_center_interval
    (Q : V → V → ℝ) (p q L W E : ℝ) (hL : 0≤L) (hW₀ : 0≤W)
    (hQ : ∀ a b,Q a b=Q b a) (hZero : ∀ a,Q a a=0)
    (hEntry : ∀ z∈Icc (min p q) (max p q),∀ a b,|signedCenter Q z a b|≤L)
    (hRow : ∀ z∈Icc (min p q) (max p q),∀ a,(∑ b,|signedCenter Q z a b|)≤W)
    (hEnergy : ∀ z∈Icc (min p q) (max p q),
      (∑ a,(∑ b,signedCenter Q z a b)^2)≤E) :
    |signedC4 (signedCenter Q q)-signedC4 (signedCenter Q p)| ≤
      ((W*E+3*L*(Fintype.card V:ℝ)*W^2)/2)*|q-p| := by
  let l := min p q
  let r := max p q
  let f := fun z => signedC4 (signedCenter Q z)
  let d := fun z => -(1/2:ℝ)*cycleFold (markPath (signedCenter Q z))
  have hd (z : ℝ) (_ : z∈Icc l r) : HasDerivWithinAt f (d z) (Icc l r) z :=
    (effective_proxy_centered_cycle_derivative Q z).hasDerivWithinAt
  have hbd (z : ℝ) (hz : z∈Ico l r) :
      ‖d z‖ ≤ (W*E+3*L*(Fintype.card V:ℝ)*W^2)/2 := by
    have hz' : z∈Icc l r := Ico_subset_Icc_self hz
    have H := effective_proxy_forecast_distinct_path_le (signedCenter Q z) L W hL hW₀
      (fun i j=>by simp only [signedCenter,hQ i j,eq_comm])
      (fun i=>by simp [signedCenter,hZero i])
      (hEntry z hz') (hRow z hz')
    have H' := H.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hEnergy z hz') hW₀) _)
    unfold d
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (show -(1/2:ℝ)≤0 by norm_num),neg_neg]
    linarith only [H']
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd r
    (right_mem_Icc.mpr (min_le_max : min p q≤max p q))
  rw [Real.norm_eq_abs] at H
  rcases le_total p q with h|h
  · simpa only [f,l,r,min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)] using H
  · rw [abs_sub_comm (signedC4 (signedCenter Q q)),abs_sub_comm q p]
    simpa only [f,l,r,min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] using H

theorem effective_proxy_forecast_center_row_shift
    (Q : V → V → ℝ) (_p q z : ℝ) (a : V) :
    (∑ b,signedCenter Q z a b) =
      (∑ b,signedCenter Q q a b)+((Fintype.card V:ℝ)-1)*(q-z) := by
  have h (b : V) : signedCenter Q z a b =
      signedCenter Q q a b+(if a=b then 0 else q-z) := by
    by_cases hb : a=b <;> simp [signedCenter,hb]
  rw [show (∑ b,signedCenter Q z a b)=
      ∑ b,(signedCenter Q q a b+(if a=b then 0 else q-z)) from sum_congr rfl (fun b _=>h b)]
  rw [sum_add_distrib]
  congr 1
  have H (b : V) : (if a=b then 0 else q-z)=(q-z)-(if a=b then q-z else 0) := by
    split <;> simp_all
  simp only [H,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,Finset.mem_univ,if_true]
  ring

/-- Polynomial finite budget, with the baseline energy measured at
the actual forecast center q. The cubic term is explicit, so that
a little-o n^(-2/3) center difference can be used without a power gain. -/
theorem effective_proxy_forecast_center_polynomial
    [Nonempty V] (Q : V → V → ℝ) (p q L W : ℝ)
    (hL : 0≤L) (hW₀ : 0≤W)
    (hQ : ∀ a b,Q a b=Q b a) (hZero : ∀ a,Q a a=0)
    (hEntry : ∀ z∈Icc (min p q) (max p q),∀ a b,|signedCenter Q z a b|≤L)
    (hRow : ∀ z∈Icc (min p q) (max p q),∀ a,(∑ b,|signedCenter Q z a b|)≤W) :
    let N := (Fintype.card V:ℝ)
    let S := ∑ a,(∑ b,signedCenter Q q a b)^2
    let d := |q-p|
    |signedC4 (signedCenter Q q)-signedC4 (signedCenter Q p)| ≤
      W*S*d + W*N^3*d^3 + (3*L*N*W^2/2)*d := by
  intro N S d
  have hN : 1≤N := by unfold N; exact_mod_cast (show 1≤Fintype.card V from Fintype.card_pos)
  have hNd : 0≤N := by linarith
  have hh (z : ℝ) (hz : z∈Icc (min p q) (max p q)) : |q-z|≤d := by
    rcases le_total p q with H|H
    · rw [min_eq_left H,max_eq_right H] at hz
      unfold d
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg (sub_nonneg.mpr H)]
      linarith only [hz.1]
    · rw [min_eq_right H,max_eq_left H] at hz
      unfold d
      rw [abs_of_nonpos (sub_nonpos.mpr hz.1),abs_of_nonpos (sub_nonpos.mpr H)]
      linarith only [hz.2]
  have hE (z : ℝ) (hz : z∈Icc (min p q) (max p q)) :
      (∑ a,(∑ b,signedCenter Q z a b)^2)≤2*S+2*N^3*d^2 := by
    have hSh : |(N-1)*(q-z)|≤N*d := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hN)]
      exact mul_le_mul (by linarith) (hh z hz) (abs_nonneg _) hNd
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hSh 2
    rw [sq_abs,mul_pow] at hSq
    calc
      _ ≤ ∑ a,(2*(∑ b,signedCenter Q q a b)^2+2*(N^2*d^2)) := by
        refine sum_le_sum fun a _ => ?_
        rw [effective_proxy_forecast_center_row_shift Q p q z a]
        nlinarith only [hSq,sq_nonneg ((∑ b,signedCenter Q q a b)-(N-1)*(q-z))]
      _ = _ := by
        unfold S
        simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
        unfold N
        ring
  have H := effective_proxy_forecast_center_interval Q p q L W (2*S+2*N^3*d^2)
    hL hW₀ hQ hZero hEntry hRow hE
  change _≤((W*(2*S+2*N^3*d^2)+3*L*N*W^2)/2)*d at H
  exact H.trans_eq (by ring)

end
end JSP960.TrueFourCycle

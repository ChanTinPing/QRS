module

public import CriticalQueryActualCodegreePerronExact
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem three_signed_square_upper (a b c : ℝ) : (a+b-c)^2≤3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

theorem actual_late_perron_coeff_squared_error [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V→ℝ) (Λ D Δ : ℝ)
    (hφ : ∀ x,hostStep G 1 φ x=Λ*φ x)
    (hNorm : ∑ x,(φ x)^2=(Fintype.card V:ℝ))
    (hΔ : ∀ y,degreeReal G y≤Δ) :
    let N : ℝ := Fintype.card V
    (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/N)^2)≤
      3*((Λ^2/N)^2*(∑ y,(φ y-1)^2)+N*((Λ^2-D^2)/N)^2+N*(Δ/N)^2) := by
  let N : ℝ := Fintype.card V
  have hN : 0<N := by change 0<(Fintype.card V:ℝ); exact_mod_cast (Fintype.card_pos (α:=V))
  dsimp only
  have hT (y : V) :
      coeff (fun x=>codegreeOff G x y) φ-D^2/N =
        (Λ^2/N)*(φ y-1)+(Λ^2-D^2)/N-(degreeReal G y/N)*φ y := by
    rw [actual_codegree_perron_coefficient G φ Λ hφ hNorm]
    ring
  dsimp only [N] at hT
  simp_rw [hT]
  have he (y : V) : ((degreeReal G y/N)*φ y)^2≤(Δ/N)^2*(φ y)^2 := by
    rw [mul_pow]
    have hh : 0≤degreeReal G y/N := div_nonneg (by unfold degreeReal; positivity) hN.le
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hh (div_le_div_of_nonneg_right (hΔ y) hN.le) _) (sq_nonneg _)
  apply (sum_le_sum (fun y _=>three_signed_square_upper _ _ _)).trans
  have hS : (∑ y,3*(((Λ^2/N)*(φ y-1))^2+((Λ^2-D^2)/N)^2+((degreeReal G y/N)*φ y)^2))≤
      ∑ y,3*(((Λ^2/N)*(φ y-1))^2+((Λ^2-D^2)/N)^2+(Δ/N)^2*(φ y)^2) := by
    apply sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (add_le_add_right (he y) _) (by norm_num)
  apply hS.trans_eq
  simp only [←mul_sum,sum_add_distrib,mul_pow,sum_const,card_univ,nsmul_eq_mul,hNorm]
  change _ = 3*((Λ^2/N)^2*(∑ y,(φ y-1)^2)+N*((Λ^2-D^2)/N)^2+N*(Δ/N)^2)
  ring

#print axioms actual_late_perron_coeff_squared_error
end
end JSP960.CriticalQuery.FixedSample

module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

theorem DegreeGateParameterJet.prod_bounds {T : Type*} (F : T→DegreeGateParameterJet)
    (L : List T) (a P Q R : ℝ) (hP : 0≤P) (hQ : 0≤Q) (hR : 0≤R)
    (hF : ∀ q∈L,|(F q).v a|≤1 ∧ |(F q).d a|≤P ∧ |(F q).dd a|≤Q ∧ |(F q).ddd a|≤R) :
    |(prod F L).v a|≤1 ∧ |(prod F L).d a|≤(L.length:ℝ)*P ∧
    |(prod F L).dd a|≤(L.length:ℝ)*Q+(L.length:ℝ)^2*P^2 ∧
    |(prod F L).ddd a|≤(L.length:ℝ)*R+3*(L.length:ℝ)^2*P*Q+(L.length:ℝ)^3*P^3 := by
  induction L with
  | nil => simp [prod,const]
  | cons x L ih =>
    obtain ⟨hp₀,hp₁,hp₂,hp₃⟩ := hF x (by simp)
    obtain ⟨ht₀,ht₁,ht₂,ht₃⟩ := ih (fun q hq=>hF q (by simp [hq]))
    simp only [prod,mul,List.length_cons,Nat.cast_succ]
    refine ⟨?_,?_,?_,?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp₀).trans ht₀
    · refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      refine (add_le_add (mul_le_mul hp₁ ht₀ (abs_nonneg _) hP)
        (mul_le_mul hp₀ ht₁ (abs_nonneg _) zero_le_one)).trans_eq ?_
      ring
    · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have h := add_le_add (add_le_add (mul_le_mul hp₂ ht₀ (abs_nonneg _) hQ)
        (mul_le_mul (mul_le_mul_of_nonneg_left hp₁ (show (0:ℝ)≤2 by norm_num)) ht₁
          (abs_nonneg _) (by positivity))) (mul_le_mul hp₀ ht₂ (abs_nonneg _) zero_le_one)
      exact h.trans (by nlinarith only [sq_nonneg P])
    · refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      have h := add_le_add (add_le_add (add_le_add
        (mul_le_mul hp₃ ht₀ (abs_nonneg _) hR)
        (mul_le_mul (mul_le_mul_of_nonneg_left hp₂ (show (0:ℝ)≤3 by norm_num)) ht₁ (abs_nonneg _) (by positivity)))
        (mul_le_mul (mul_le_mul_of_nonneg_left hp₁ (show (0:ℝ)≤3 by norm_num)) ht₂ (abs_nonneg _) (by positivity)))
        (mul_le_mul hp₀ ht₃ (abs_nonneg _) zero_le_one)
      exact h.trans (by nlinarith only [show 0≤P*Q by positivity,show 0≤P^3 by positivity,
        show 0≤(L.length:ℝ)*P^3 by positivity,show 0≤(L.length:ℝ)*P*Q by positivity])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

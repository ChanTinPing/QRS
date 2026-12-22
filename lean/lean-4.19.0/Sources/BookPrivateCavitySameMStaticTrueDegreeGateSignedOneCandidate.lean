module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstResidual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_signed_one_candidate_log (a k v l r u w y B D : ℝ)
    (ha : 0≤a) (ha₁ : a≤1) (hk : 0≤k) (hka : a*k≤1)
    (hB : 0≤B) (hv : |v|≤B) (hD : |v-1|≤D) :
    |l+r-v*((1-a*k)*(l+r+u+w+y)-k)|≤
      (D+k)*(|l|+|r|)+B*(|u|+|w|+|y|)+B*k := by
  let q := 1-a*k
  have hql : 0≤q := sub_nonneg.mpr hka
  have hqu : q≤1 := sub_le_self _ (mul_nonneg ha hk)
  have hb : |q*v|≤B := by
    rw [abs_mul,abs_of_nonneg hql]
    exact (mul_le_of_le_one_left (abs_nonneg _) hqu).trans hv
  have hq : |1-q*v|≤D+k := by
    rw [show 1-q*v=-(q*(v-1))+a*k by dsimp [q]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg,abs_mul,abs_of_nonneg hql]
      exact (mul_le_of_le_one_left (abs_nonneg _) hqu).trans hD
    · rw [abs_of_nonneg (mul_nonneg ha hk)]
      exact mul_le_of_le_one_left hk ha₁
  rw [show l+r-v*((1-a*k)*(l+r+u+w+y)-k)=(1-q*v)*(l+r)-(q*v)*(u+w+y)+v*k by
    dsimp [q]; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul hq (abs_add_le _ _) (abs_nonneg _) ((abs_nonneg _).trans hq)
  · rw [abs_mul]
    exact mul_le_mul hb ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (abs_nonneg _) hB
  · rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_right hv hk

theorem degree_gate_signed_one_candidate_hit (a k v l r u w B : ℝ)
    (ha : 0≤a) (hk : 0≤k) (hka : a*k≤1) (hB : 0≤B) (hv : |v|≤B) :
    |v*((1-a*k)*(l+r+u+w)-k)|≤B*(|l|+|r|+|u|+|w|+k) := by
  have hq : |1-a*k|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hka)]
    exact sub_le_self _ (mul_nonneg ha hk)
  rw [abs_mul]
  apply mul_le_mul hv _ (abs_nonneg _) hB
  refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg hk)))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans
    ((abs_add_le _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

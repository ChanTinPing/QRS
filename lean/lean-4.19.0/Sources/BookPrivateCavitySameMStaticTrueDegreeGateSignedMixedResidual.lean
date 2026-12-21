module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProducts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_mixed_residual {T : Type*} (A : Finset T)
    (b k v l r u w y F : T→ℝ) (a B D K M N m C : ℝ)
    (ha : 0≤a) (hB : 0≤B) (hD : 0≤D) (hm : 0≤m)
    (hbk : ∀ t∈A,b t=(1-a*k t)*v t)
    (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hv : ∀ t∈A,|v t|≤B ∧ |v t-1|≤D)
    (hK : ∑ t∈A,k t≤K)
    (hl : ∑ t∈A,|l t|≤M) (hr : ∑ t∈A,|r t|≤M)
    (hlp : ∀ t∈A,|l t|≤m) (hrp : ∀ t∈A,|r t|≤m)
    (hu : ∑ t∈A,|u t|≤N) (hw : ∑ t∈A,|w t|≤N) (hy : ∑ t∈A,|y t|≤N)
    (hF : ∑ t∈A,|F t|≤C) :
    ∑ t∈A, |(b t-1)*(l t+r t)+b t*(u t+w t+y t)+F t| ≤
      2*D*M + (2*m*a*B)*K+3*B*N+C := by
  have hS (t : T) (ht : t∈A) :
      |(b t-1)*(l t+r t)+b t*(u t+w t+y t)+F t| ≤
      D*(|l t|+|r t|)+(2*m*a*B)*k t+B*(|u t|+|w t|+|y t|)+|F t| := by
    have hW : 0≤1-a*k t := sub_nonneg.mpr (hk t ht).2
    have hW' : 1-a*k t≤1 := sub_le_self _ (mul_nonneg ha (hk t ht).1)
    have hE : b t-1=(v t-1)-(a*k t)*v t := by rw [hbk t ht]; ring
    have h1 : |(b t-1)*(l t+r t)| ≤ D*(|l t|+|r t|)+(2*m*a*B)*k t := by
      rw [hE,sub_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hv t ht).2 (abs_add_le _ _) (abs_nonneg _) hD
      · rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg ha (hk t ht).1)]
        have hL : |l t+r t|≤2*m := (abs_add_le _ _).trans ((add_le_add (hlp t ht) (hrp t ht)).trans_eq (by ring))
        calc
          _ ≤ a*k t*B*(2*m) := mul_le_mul
            (mul_le_mul_of_nonneg_left (hv t ht).1 (mul_nonneg ha (hk t ht).1)) hL (abs_nonneg _) (mul_nonneg (mul_nonneg ha (hk t ht).1) hB)
          _ = _ := by ring
    have h2 : |b t*(u t+w t+y t)|≤B*(|u t|+|w t|+|y t|) := by
      rw [hbk t ht,abs_mul,abs_mul,abs_of_nonneg hW]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hW').trans (hv t ht).1)
        ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) (abs_nonneg _) hB
    exact (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans (add_le_add h1 h2)) _)
  refine (sum_le_sum hS).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  have hlr : (∑ t∈A,(|l t|+|r t|))≤M+M := by
    rw [sum_add_distrib]
    exact add_le_add hl hr
  have huv : (∑ t∈A,(|u t|+|w t|+|y t|))≤N+N+N := by
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add (add_le_add hu hw) hy
  have h1 := mul_le_mul_of_nonneg_left hlr hD
  have h2 := mul_le_mul_of_nonneg_left hK (show 0≤2*m*a*B by positivity)
  have h3 := mul_le_mul_of_nonneg_left huv hB
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) hF).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

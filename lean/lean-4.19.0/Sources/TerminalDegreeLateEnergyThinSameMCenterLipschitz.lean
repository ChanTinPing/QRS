module

public import TerminalDegreeLateEnergyThinSameMMeanFinish
public import TerminalEdgeMassNativeSuffixCanonicalNoise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem c4_path_weight_sum (E : V→V→ℝ) (D : ℝ) (hE : ∀ a b,0≤E a b)
    (hD : 0≤D) (hRow : ∀ a,∑ b,E a b≤D) :
    (∑ a,∑ b,∑ c,∑ d,E a b*E b c*E c d)≤(Fintype.card V:ℝ)*D^3 := by
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_le_sum
  intro a _
  calc
    (∑ b,∑ c,∑ d,E a b*E b c*E c d) ≤ ∑ b,∑ c,E a b*E b c*D := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hRow c) (mul_nonneg (hE a b) (hE b c))
    _ ≤ ∑ b,E a b*(D*D) := by
      apply sum_le_sum
      intro b _
      simp_rw [mul_assoc,←mul_sum,←sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRow b) hD) (hE a b)
    _ ≤ D^3 := by
      rw [←sum_mul,pow_succ,pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hRow a) (mul_nonneg hD hD)

omit [DecidableEq V] in
theorem c4_quad_sum_rotate (f : V→V→V→V→ℝ) :
    (∑ a,∑ b,∑ c,∑ d,f b c d a)=(∑ a,∑ b,∑ c,∑ d,f a b c d) := by
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  rw [sum_comm]

theorem c4_center_lipschitz (A : V→V→Bool) (p q D : ℝ)
    (p0 : 0≤p) (q0 : 0≤q) (D0 : 0≤D)
    (hRows : ∀ a,observedDegree A a+(Fintype.card V:ℝ)*max p q≤D) :
    |signedC4 (centeredAdjacency A p)-signedC4 (centeredAdjacency A q)|≤
      |p-q| *((Fintype.card V:ℝ)*D^3/2) := by
  let E (a b : V) := (if A a b then (1:ℝ) else 0)+max p q
  have hE (a b : V) : 0≤E a b := add_nonneg (by split <;> norm_num) (p0.trans (le_max_left _ _))
  have hRow (a : V) : ∑ b,E a b≤D := by
    unfold E
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact hRows a
  have hAbs (a b : V) (x : ℝ) (hx₀ : 0≤x) (hx : x≤max p q) :
      |centeredAdjacency A x a b|≤E a b := by
    by_cases he : a=b
    · simp [he,hE b b]
    · change |(if a=b then 0 else (if A a b then 1 else 0)-x)|≤E a b
      rw [ite_eq_right he]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hx₀,abs_of_nonneg (by split <;> norm_num : 0≤(if A a b then (1:ℝ) else 0))]
        exact add_le_add_right hx _)
  have hx (a b : V) :
      |centeredAdjacency A p a b-centeredAdjacency A q a b|≤|p-q| := by
    by_cases h : a=b
    · simp [h,abs_nonneg]
    · rw [centeredAdjacency,ite_eq_right h,centeredAdjacency,ite_eq_right h,
        show (((if A a b then (1:ℝ) else 0)-p)-((if A a b then 1 else 0)-q))=-(p-q) by ring,abs_neg]
  let P (a b c d : V) := E a b*E b c*E c d
  have hCore (a b c d : V) :
      |(if distinctCycle a b c d then cycleWeight (centeredAdjacency A p) a b c d else 0)-
       (if distinctCycle a b c d then cycleWeight (centeredAdjacency A q) a b c d else 0)|≤
      |p-q| *(P a b c d+P b c d a+P c d a b+P d a b c) := by
    by_cases hD : distinctCycle a b c d
    · simp only [hD,ite_true,cycleWeight]
      let x := centeredAdjacency A p
      let y := centeredAdjacency A q
      let T1 := (x a b-y a b)*x b c*x c d*x d a
      let T2 := y a b*(x b c-y b c)*x c d*x d a
      let T3 := y a b*y b c*(x c d-y c d)*x d a
      let T4 := y a b*y b c*y c d*(x d a-y d a)
      have hT : x a b*x b c*x c d*x d a-y a b*y b c*y c d*y d a=T1+T2+T3+T4 := by
        dsimp [T1,T2,T3,T4]; ring
      change |x a b*x b c*x c d*x d a-y a b*y b c*y c d*y d a|≤_
      rw [hT]
      have hp' := fun a b=>hAbs a b p p0 (le_max_left p q)
      have hq' := fun a b=>hAbs a b q q0 (le_max_right p q)
      have H1 : |T1|≤|p-q| *P b c d a := by
        dsimp [T1,P]; simp only [abs_mul]
        have H := mul_le_mul (mul_le_mul (mul_le_mul (hx a b) (hp' b c) (abs_nonneg _) (abs_nonneg _))
          (hp' c d) (abs_nonneg _) (by positivity)) (hp' d a) (abs_nonneg _) (by positivity)
        exact H.trans_eq (by ring)
      have H2 : |T2|≤|p-q| *P c d a b := by
        dsimp [T2,P]; simp only [abs_mul]
        have H := mul_le_mul (mul_le_mul (mul_le_mul (hq' a b) (hx b c) (abs_nonneg _) (hE a b))
          (hp' c d) (abs_nonneg _) (by positivity)) (hp' d a) (abs_nonneg _) (by positivity)
        exact H.trans_eq (by ring)
      have H3 : |T3|≤|p-q| *P d a b c := by
        dsimp [T3,P]; simp only [abs_mul]
        have H := mul_le_mul (mul_le_mul (mul_le_mul (hq' a b) (hq' b c) (abs_nonneg _) (hE a b))
          (hx c d) (abs_nonneg _) (by positivity)) (hp' d a) (abs_nonneg _) (by positivity)
        exact H.trans_eq (by ring)
      have H4 : |T4|≤|p-q| *P a b c d := by
        dsimp [T4,P]; simp only [abs_mul]
        have H := mul_le_mul (mul_le_mul (mul_le_mul (hq' a b) (hq' b c) (abs_nonneg _) (hE a b))
          (hq' c d) (abs_nonneg _) (by positivity)) (hx d a) (abs_nonneg _) (by positivity)
        exact H.trans_eq (by ring)
      have hL := (abs_add_le (T1+T2+T3) T4).trans (add_le_add_left
        ((abs_add_le (T1+T2) T3).trans (add_le_add_left (abs_add_le T1 T2) _)) _)
      apply hL.trans
      have H := add_le_add (add_le_add (add_le_add H1 H2) H3) H4
      exact H.trans_eq (by ring)
    · simp only [hD,ite_false,sub_self,abs_zero]
      exact mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (add_nonneg
        (by dsimp [P]; positivity) (by dsimp [P]; positivity)) (by dsimp [P]; positivity)) (by dsimp [P]; positivity))
  unfold signedC4
  rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),div_le_iff₀ (by norm_num : (0:ℝ)<8)]
  simp only [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun a _=> (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _=>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _=>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _=>hCore a b c d)))).trans ?_
  simp only [mul_add,sum_add_distrib,←mul_sum]
  have S1 := c4_quad_sum_rotate P
  have S2 := c4_quad_sum_rotate (fun a b c d=>P b c d a)
  have S3 := c4_quad_sum_rotate (fun a b c d=>P c d a b)
  rw [S3,S2,S1]
  have H := mul_le_mul_of_nonneg_left (c4_path_weight_sum E D hE D0 hRow) (abs_nonneg (p-q))
  linarith only [H]

#print axioms c4_center_lipschitz
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

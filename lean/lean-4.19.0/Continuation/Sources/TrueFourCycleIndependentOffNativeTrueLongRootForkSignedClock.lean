module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRimInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem off_native_root_signed_arm_pair (u a : ℕ) (ha : a≤u) (s : ℝ) :
    offNativeSignedArm s a*offNativeSignedArm s (u-a)=
      (u.choose a:ℝ)*((-s)^u/(u.factorial:ℝ)) := by
  unfold offNativeSignedArm
  have h : (u.choose a:ℝ)*(a.factorial:ℝ)*((u-a).factorial:ℝ)=u.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hA : (a.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero a)
  have hB : ((u-a).factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (u-a))
  have hU : (u.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero u)
  rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le ha]
  field_simp
  rw [←h]
  ring

theorem off_native_root_signed_triangle_poly (J : ℕ) (s : ℝ) :
    (∑ w∈offNativeRootForkTriangle J,offNativeSignedArm s w.1*offNativeSignedArm s w.2)=
      ∑ u∈range (J+1),(-2*s)^u/(u.factorial:ℝ) := by
  let T := (range (J+1)).sigma (fun m=>range (m+1))
  have hReindex :
      (∑ w∈offNativeRootForkTriangle J,offNativeSignedArm s w.1*offNativeSignedArm s w.2)=
        ∑ q∈T,offNativeSignedArm s q.2*offNativeSignedArm s (q.1-q.2) := by
    refine Finset.sum_bij' (fun w _=>⟨w.1+w.2,w.1⟩)
      (fun q _=>(q.2,q.1-q.2)) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      have H := (mem_filter.mp hw).2
      have hSum : w.1+w.2 < J+1 := by omega
      have hLeft : w.1 < w.1+w.2+1 := by omega
      exact mem_sigma.mpr ⟨mem_range.mpr hSum,mem_range.mpr hLeft⟩
    · intro q hq
      obtain ⟨hU,hA⟩ := mem_sigma.mp hq
      have hu := mem_range.mp hU
      have ha := mem_range.mp hA
      have hLeft : q.2 < J+1 := by omega
      have hRight : q.1-q.2 < J+1 := by omega
      have hSum : q.2+(q.1-q.2) ≤ J := by omega
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hLeft,mem_range.mpr hRight⟩,hSum⟩
    · intro w hw
      exact Prod.ext rfl (Nat.add_sub_cancel_left w.1 w.2)
    · intro q hq
      have h := mem_range.mp (mem_sigma.mp hq).2
      have hEq : q.2+ (q.1-q.2)=q.1 := by omega
      cases q
      simp [hEq]
    · intro w hw
      have hEq : w.1+w.2-w.1=w.2 := by omega
      simp [hEq]
  rw [hReindex]
  unfold T
  rw [Finset.sum_sigma]
  apply sum_congr rfl
  intro u _
  calc
    _ = ∑ a∈range (u+1),(u.choose a:ℝ)*((-s)^u/(u.factorial:ℝ)) := by
      apply sum_congr rfl
      intro a ha
      exact off_native_root_signed_arm_pair u a (Nat.le_of_lt_succ (mem_range.mp ha)) s
    _ = _ := by
      rw [←Finset.sum_mul]
      have hChoose : (∑ a∈range (u+1),(u.choose a:ℝ))=(2:ℝ)^u := by exact_mod_cast Nat.sum_range_choose u
      rw [hChoose,←mul_div_assoc,←mul_pow]
      congr 2
      ring

theorem off_native_true_long_root_signed_clock (J L : ℕ) (hJ : 2*L≤J) (s : ℝ) :
    (∑ w∈offNativeRootForkLongLengths J L,offNativeSignedArm s w.1*offNativeSignedArm s w.2)=
      (∑ u∈range (J+1),(-2*s)^u/(u.factorial:ℝ))-(offNativeSignedShortArmPoly L s)^2 := by
  rw [off_native_root_signed_rectangle_exact J L hJ s,off_native_root_signed_triangle_poly]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

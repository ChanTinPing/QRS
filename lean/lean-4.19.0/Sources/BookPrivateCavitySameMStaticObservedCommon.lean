module

public import BookPrivateCavitySameMStaticObservedPhysicalMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

/-- No conditioning of the minimum law: its contribution is dominated by the
constant static fibre weight, whereas the geometric gate is visible on that fibre. -/
theorem common_observation_weighted_moment {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] (observe : X→Y)
    (realMass : X→ℝ) (staticWeight : Y→ℝ) (kept : X→Bool)
    (visible : Y→Bool) (moment : X→ℝ) (B : ℝ)
    (hW : ∀ y, 0≤staticWeight y) (hMom : ∀ x, 0≤moment x) (hB : 0≤B)
    (hTotal : ∑ x,staticWeight (observe x)≤1)
    (hLocal : ∀ y, visible y=true →
      (∑ x ∈ Finset.univ.filter (fun x=>observe x=y), moment x)≤
        B*((Finset.univ.filter (fun x=>observe x=y)).card:ℝ))
    (hKeep : ∀ x, kept x=true → visible (observe x)=true) :
    (∑ x, min (realMass x) (staticWeight (observe x)) *
      (if kept x then moment x else 0))≤B := by
  classical
  have hw :
      (∑ x, min (realMass x) (staticWeight (observe x)) *
          (if kept x then moment x else 0)) ≤
      ∑ x, staticWeight (observe x)*(if visible (observe x) then moment x else 0) := by
    apply Finset.sum_le_sum
    intro x _
    cases hk : kept x
    · simp only [hk,Bool.false_eq_true,if_false,mul_zero]
      split
      · exact mul_nonneg (hW _) (hMom _)
      · simp
    · simp [hk,hKeep x hk]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hMom x)
  refine hw.trans ?_
  have hf (y : Y) :
      (∑ x ∈ Finset.univ.filter (fun x=>observe x=y),
        staticWeight (observe x)*(if visible (observe x) then moment x else 0)) ≤
      ∑ x ∈ Finset.univ.filter (fun x=>observe x=y), staticWeight (observe x)*B := by
    have hchange (x : X) (hx : x ∈ Finset.univ.filter (fun x=>observe x=y)) :
        observe x=y := (Finset.mem_filter.mp hx).2
    have hc (f : Y→X→ℝ) :
        (∑ x ∈ Finset.univ.filter (fun x=>observe x=y), f (observe x) x)=
          ∑ x ∈ Finset.univ.filter (fun x=>observe x=y), f y x :=
            Finset.sum_congr rfl (fun x hx=>by rw [hchange x hx])
    rw [hc (fun y x=>staticWeight y*(if visible y then moment x else 0)),
        hc (fun y _=>staticWeight y*B)]
    cases hy : visible y
    · simp only [hy,Bool.false_eq_true,if_false,mul_zero,Finset.sum_const_zero]
      exact Finset.sum_nonneg (fun _ _=>mul_nonneg (hW y) hB)
    · simp only [hy,if_true,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((hLocal y hy).trans_eq (mul_comm _ _)) (hW y)
  have hAll := Finset.sum_le_sum (fun y (_ : y∈Finset.univ)=>hf y)
  rw [Finset.sum_fiberwise,Finset.sum_fiberwise] at hAll
  refine hAll.trans ?_
  rw [←Finset.sum_mul]
  simpa using (mul_le_mul_of_nonneg_right hTotal hB)

end JSP960.BookPrivateCavity.SameM

module

public import CriticalQueryTrueResidualForestInducedDecoratedCount
public import CriticalQueryTrueResidualForestIsolationExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestDecoratedFinish (A : V→V→ℝ) (par : List V→V)
    (bad : List V→V→Prop) [DecidableRel bad] (F : List V→ℝ) :
    ℕ→List V→ℝ
  | 0, seen => F seen
  | k+1, seen => ∑ x : V,if bad seen x then 0 else
    A (par seen) x*forestDecoratedFinish A par bad F k (seen++[x])

omit [DecidableEq V] in
theorem forest_decorated_finish_slice_linear
    (A : V→V→ℝ) (par : List V→V) (bad : List V→V→Prop) [DecidableRel bad]
    (F : Finset V→List V→ℝ) (H : Finset V) (k s : ℕ) (seen : List V) :
    sliceMean H k (fun S=>forestDecoratedFinish A par bad (F S) s seen)=
      forestDecoratedFinish A par bad (fun w=>sliceMean H k (fun S=>F S w)) s seen := by
  induction s generalizing seen with
  | zero => rfl
  | succ s ih =>
    simp only [forestDecoratedFinish]
    rw [sliceMean_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : bad seen x
    · simp only [ite_eq_left hx]
      simp [sliceMean]
    · simp only [ite_eq_right hx,sliceMean_smul,ih]

omit [DecidableEq V] in
theorem forest_decorated_finish_nodup_sandwich
    (G : SimpleGraph V) (A : V→V→ℝ) (par : List V→V) (F : List V→ℝ)
    (L U : ℝ) (hA : ∀ x y,0≤A x y) (S k : ℕ) (seen : List V)
    (hn : seen.Nodup) (hs : seen.length+k=S)
    (hF : ∀ w : List V,w.Nodup → w.length=S → L≤F w ∧ F w≤U) :
    let bad := forestDecoratedChordBad G par
    L*forestForbiddenDecorationMass A par bad k seen≤forestDecoratedFinish A par bad F k seen ∧
      forestDecoratedFinish A par bad F k seen≤U*forestForbiddenDecorationMass A par bad k seen := by
  classical
  dsimp only
  induction k generalizing seen with
  | zero =>
    simp only [forestForbiddenDecorationMass,forestDecoratedFinish,mul_one]
    exact hF seen hn (by simpa using hs)
  | succ k ih =>
    simp only [forestForbiddenDecorationMass,forestDecoratedFinish,mul_sum]
    have hT (x : V) (hx : ¬forestDecoratedChordBad G par seen x) :
        (seen++[x]).Nodup ∧ (seen++[x]).length+k=S := by
      refine ⟨List.nodup_append.mpr ⟨hn,by simp,?_⟩,?_⟩
      · intro z hz y hy hzy
        have hy' : y=x := by simpa using hy
        exact hx (Or.inl ((hzy.trans hy') ▸ hz))
      · simp only [List.length_append,List.length_singleton]
        omega
    constructor
    · apply sum_le_sum
      intro x _
      by_cases hx : forestDecoratedChordBad G par seen x
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,mul_left_comm L]
        exact mul_le_mul_of_nonneg_left (ih _ (hT x hx).1 (hT x hx).2).1 (hA _ _)
    · apply sum_le_sum
      intro x _
      by_cases hx : forestDecoratedChordBad G par seen x
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,mul_left_comm U]
        exact mul_le_mul_of_nonneg_left (ih _ (hT x hx).1 (hT x hx).2).2 (hA _ _)

end
end JSP960.CriticalQuery.FixedSample


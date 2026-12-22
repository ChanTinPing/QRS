module

public import CriticalQueryTrueResidualForestPhysicalCycleCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Attach one vertex at a time. The next parent can depend on all labels
already exposed; only the physical row cap matters in the collision bill. -/
def forestDecorationMass (A : V→V→ℝ) (par : List V→V) : ℕ→List V→ℝ
  | 0, _ => 1
  | k+1, seen => ∑ x : V,if x∈seen then 0 else
      A (par seen) x*forestDecorationMass A par k (seen++[x])

theorem forest_decoration_mass_corridor
    (P : V→V→ℝ) (par : List V→V) (b : ℝ) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (k : ℕ) (seen : List V) :
    0≤forestDecorationMass P par k seen ∧
    forestDecorationMass P par k seen≤1 ∧
    1-b*(k:ℝ)*((seen.length:ℝ)+k)≤forestDecorationMass P par k seen := by
  induction k generalizing seen with
  | zero => simp [forestDecorationMass]
  | succ k ih =>
      let W := fun x=>forestDecorationMass P par k (seen++[x])
      let p := P (par seen)
      have hp (x : V) : 0≤p x := hP _ _
      constructor
      · unfold forestDecorationMass
        exact sum_nonneg (fun x _=>by
          by_cases hx : x∈seen
          · rw [ite_eq_left hx]
          · rw [ite_eq_right hx]; exact mul_nonneg (hp x) (ih _).1)
      constructor
      · rw [forestDecorationMass,←hRow (par seen)]
        exact sum_le_sum (fun x _=>by
          by_cases hx : x∈seen
          · rw [ite_eq_left hx]; exact hp x
          · rw [ite_eq_right hx]; simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left (ih (seen++[x])).2.1 (hp x)))
      · let c := b*(k:ℝ)*((seen.length:ℝ)+1+k)
        have hc : 0≤c := by unfold c; positivity
        have hR : 1-forestDecorationMass P par (k+1) seen=
            ∑ x : V,if x∈seen then p x else p x*(1-W x) := by
          rw [forestDecorationMass,←hRow (par seen),←sum_sub_distrib]
          exact sum_congr rfl (fun x _=>by
            by_cases hx : x∈seen
            · rw [ite_eq_left hx,ite_eq_left hx,sub_zero]
            · rw [ite_eq_right hx,ite_eq_right hx,hRow]; unfold p W; ring)
        have hOne (x : V) : 1-W x≤c := by
          have h := (ih (seen++[x])).2.2
          simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at h
          unfold W c
          linarith only [h]
        have hE : 1-forestDecorationMass P par (k+1) seen≤(seen.length:ℝ)*b+c := by
          rw [hR]
          calc
            _ ≤ ∑ x : V,((if x∈seen then b else 0)+p x*c) := by
              apply sum_le_sum
              intro x _
              by_cases hx : x∈seen
              · rw [ite_eq_left hx,ite_eq_left hx]
                exact (hCap _ _).trans (le_add_of_nonneg_right (mul_nonneg (hp _) hc))
              · rw [ite_eq_right hx,ite_eq_right hx,zero_add]
                exact mul_le_mul_of_nonneg_left (hOne x) (hp x)
            _ ≤ _ := by
              rw [sum_add_distrib,←sum_mul,show (∑ x,p x)=1 from hRow _,one_mul]
              apply add_le_add_left
              rw [←sum_filter,sum_const,nsmul_eq_mul]
              have he : (univ.filter (·∈seen))=seen.toFinset := by ext x; simp
              rw [he]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le seen) hb
        have hBudget : (seen.length:ℝ)*b+c≤b*((k+1:ℕ):ℝ)*((seen.length:ℝ)+((k+1:ℕ):ℝ)) := by
          unfold c
          push_cast
          nlinarith only [mul_nonneg hb (show 0≤(k:ℝ)+1 by positivity)]
        linarith only [hE.trans hBudget]

theorem forest_decoration_degree_sandwich (A P : V→V→ℝ) (d : V→ℝ)
    (par : List V→V) (lo hi : ℝ) (hlo : 0≤lo) (hhi : 0≤hi)
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hP : ∀ x y,0≤P x y)
    (hA : ∀ x y,A x y=d x*P x y) (k : ℕ) (seen : List V) :
    0≤forestDecorationMass P par k seen ∧
    lo^k*forestDecorationMass P par k seen≤forestDecorationMass A par k seen ∧
    forestDecorationMass A par k seen≤hi^k*forestDecorationMass P par k seen := by
  induction k generalizing seen with
  | zero => simp [forestDecorationMass]
  | succ k ih =>
    simp only [forestDecorationMass]
    refine ⟨sum_nonneg (fun x _=>by
      by_cases hx : x∈seen
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx]; exact mul_nonneg (hP _ _) (ih _).1),?_⟩
    constructor
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : x∈seen
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,hA,pow_succ']
        have hP0 := hP (par seen) x
        have hA0 := mul_nonneg (hlo.trans (hd (par seen)).1) hP0
        have hT0 := mul_nonneg (pow_nonneg hlo k) (ih (seen++[x])).1
        calc
          _ = (lo*P (par seen) x)*(lo^k*forestDecorationMass P par k (seen++[x])) := by ring
          _ ≤ (d (par seen)*P (par seen) x)*(lo^k*forestDecorationMass P par k (seen++[x])) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _).1 hP0) hT0
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (seen++[x])).2.1 hA0
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : x∈seen
      · rw [ite_eq_left hx,ite_eq_left hx,mul_zero]
      · rw [ite_eq_right hx,ite_eq_right hx,hA,pow_succ']
        have hP0 := hP (par seen) x
        have hA0 := mul_nonneg (hlo.trans (hd (par seen)).1) hP0
        have hT0 := mul_nonneg (pow_nonneg hhi k) (ih (seen++[x])).1
        calc
          _ ≤ (d (par seen)*P (par seen) x)*(hi^k*forestDecorationMass P par k (seen++[x])) :=
            mul_le_mul_of_nonneg_left (ih (seen++[x])).2.2 hA0
          _ ≤ (hi*P (par seen) x)*(hi^k*forestDecorationMass P par k (seen++[x])) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _).2 hP0) hT0
          _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQueryTrueResidualForestChordActualLeadingClean
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

/-- A component's minimum selected tests: loop, single 2-piece edge,
parallel/extra test at two pieces, or a spanning tree on at least three. -/
def forestChordMinimalTests (h : ℕ) (multiple : Bool) : ℕ :=
  if h≤1 then 1 else if h=2 then if multiple then 2 else 1 else h-1

theorem forest_chord_component_defect (h : ℕ) (multiple : Bool) (hh : 0<h) :
    h≤2*forestChordMinimalTests h multiple ∧
      ((h≠2 ∨ multiple=true) → h+1≤2*forestChordMinimalTests h multiple) := by
  unfold forestChordMinimalTests
  by_cases h₁ : h≤1
  · simp only [h₁,if_true]
    omega
  · by_cases h₂ : h=2
    · subst h
      cases multiple <;> simp [forestChordMinimalTests,h₁]
    · simp only [h₁,h₂,if_false]
      omega

theorem forest_chord_total_pattern_defect {I : Type*} (S : Finset I)
    (h : I→ℕ) (m : I→Bool) (hPos : ∀ i∈S,0<h i)
    (hBad : ∃ i∈S,(h i≠2 ∨ m i=true)) :
    (∑ i∈S,h i)+1≤2*(∑ i∈S,forestChordMinimalTests (h i) (m i)) := by
  classical
  obtain ⟨i,hi,hb⟩ := hBad
  have hEdge := (forest_chord_component_defect (h i) (m i) (hPos i hi)).2 hb
  have hRest : ∑ j∈S.erase i,h j≤ 2*(∑ j∈S.erase i,forestChordMinimalTests (h j) (m j)) := by
    rw [mul_sum]
    exact sum_le_sum (fun j hj=>
      (forest_chord_component_defect (h j) (m j) (hPos j (mem_erase.mp hj).2)).1)
  simpa only [sum_erase_add _ _ hi] using
    (show (∑ j∈S.erase i,h j)+h i+1 ≤
        2*((∑ j∈S.erase i,forestChordMinimalTests (h j) (m j))+forestChordMinimalTests (h i) (m i))
      by omega)

/-- Once k²u≤1, any fixed chord pattern with at least one defect
is bounded by ku, even without keeping the finer four cases separate. -/
theorem forest_chord_pattern_power (k u : ℝ) (q s : ℕ) (hk : 1≤k)
    (hu : 0≤u) (hSmall : k^2*u≤1) (hDef : q+1≤2*s) :
    k^q*u^s≤k*u := by
  have hs : 0<s := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hq : q≤2*t+1 := by omega
  calc
    _ ≤ k^(2*t+1)*u^(t+1) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hq) (pow_nonneg hu _)
    _ = (k*u)*(k^2*u)^t := by rw [pow_succ,pow_succ,pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hk) hu)
      (pow_le_one₀ (mul_nonneg (sq_nonneg _) hu) hSmall)
end
end JSP960.CriticalQuery.FixedSample

module

public import Response.SATModel.PriorCap
@[expose] public section

/-!
# The 62-coordinate diagonal threshold

The weight at index n uses the last recorded order ≤ min(n+1,63).
The only nonzero part of (β W − τ)₊ has support in n < 62.
-/
noncomputable section
namespace Response.SATModel.Field
open Real
open ER (Law)
open SATSign (orbitRows)
open scoped RealInnerProductSpace

def rowAt (i : ℕ) : Row :=
  orbitRows.getD (if i<39 then min i 35 else if i<44 then 36 else
    if i<49 then 37 else if i<55 then 38 else if i<62 then 39 else 40) (0,0,0)

set_option maxHeartbeats 4000000 in
theorem row_small : ∀ i : Fin 62, rowAt i.val ∈ orbitRows ∧
    (rowAt i.val).1 ≤ i.val+1 ∧ 73531302 ≤ (rowAt i.val).2.2 ∧
    (rowAt i.val).2.2 ≤ 4291995953 := by decide +kernel

theorem row_big {i : ℕ} (hi : 62 ≤ i) : rowAt i = (63,62909835,62920342) := by
  simp only [rowAt,ite_eq_right (show ¬i<39 by omega),ite_eq_right (show ¬i<44 by omega),
    ite_eq_right (show ¬i<49 by omega),ite_eq_right (show ¬i<55 by omega),ite_eq_right (not_lt.mpr hi)]
  rfl

theorem row_all (i : ℕ) : rowAt i ∈ orbitRows ∧ (rowAt i).1 ≤ i+1 ∧
    (60000000:ℝ) ≤ (rowAt i).2.2 ∧ ((rowAt i).2.2 : ℝ) ≤ 4300000000 := by
  by_cases hi : i<62
  · obtain ⟨h,h₁,h₂,h₃⟩ := row_small ⟨i,hi⟩
    have hl : (73531302 : ℝ) ≤ (rowAt i).2.2 := by exact_mod_cast h₂
    have hu : ((rowAt i).2.2 : ℝ) ≤ 4291995953 := by exact_mod_cast h₃
    exact ⟨h,h₁,by linarith,by linarith⟩
  rw [row_big (not_lt.mp hi)]
  exact ⟨by decide +kernel,by dsimp; omega,by norm_num,by norm_num⟩

def gridWeight : Weight :=
  ⟨fun i => ((rowAt i).2.2 : ℝ) / 10000000000,
    fun i => by linarith only [(row_all i).2.2.1],
    0.43,fun i => by linarith only [(row_all i).2.2.2]⟩

theorem grid_span (i : ℕ) : 0.006 ≤ gridWeight i ∧ gridWeight i ≤ 0.43 := by
  obtain ⟨_,_,hl,hu⟩ := row_all i
  simp only [gridWeight]
  constructor <;> linarith

theorem grid_pos (i : ℕ) : 0 < gridWeight i := lt_of_lt_of_le (by norm_num) (grid_span i).1

theorem grid_under {P : Law} (hp : P ∈ Box) : Under gridWeight (vector P) := by
  intro i
  rw [vector_coord hp.2.1]
  obtain ⟨h,h₁,_⟩ := row_all i
  refine ⟨(moment_mem _ _).1,(moment_down P h₁).trans ?_⟩
  simp only [gridWeight]
  linarith only [(endpoints hp h).2]

theorem grid_first {P : Law} (hp : P ∈ Box) : 0.429 < moment P 1 := by
  have h := (endpoints hp (r := (1,4291990799,4291995953)) (by decide +kernel)).1
  norm_num at h
  linarith

def excess : Weight :=
  ⟨fun i => max (12.80036 * gridWeight i - 0.0806) 0,
    fun _ => le_max_right _ _,6,fun i => max_le
      (by linarith only [(grid_span i).2]) (by norm_num)⟩
def balance : Weight :=
  ⟨fun i => min (12.80036 * gridWeight i) 0.0806,
    fun i => le_min (by linarith only [grid_pos i]) (by norm_num),
    0.0806,fun _ => min_le_right _ _⟩

theorem excess_on {i : ℕ} (hi : i < 62) :
    0 < excess i ∧ excess i = 12.80036 * gridWeight i - 0.0806 := by
  have hl : (73531302 : ℝ) ≤ (rowAt i).2.2 := by exact_mod_cast (row_small ⟨i,hi⟩).2.2.1
  have ht : 0 < 12.80036 * gridWeight i - 0.0806 := by
    simp only [gridWeight]
    linarith
  simp only [excess,max_eq_left ht.le]
  exact ⟨ht,trivial⟩

theorem excess_off {i : ℕ} (hi : 62 ≤ i) : excess i = 0 := by
  simp only [excess,gridWeight,row_big hi]
  norm_num

theorem split_grid (i : ℕ) : excess i + balance i = 12.80036*gridWeight i := by
  simp only [excess,balance]
  rcases le_total (12.80036*gridWeight i) 0.0806 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]

def LowBlock (d : ℝ) (P : Law) : Prop :=
  Paid (responseForm d P) excess (0.925-0.0806)

theorem grid_rating {P Q : Law} {d : ℝ} (hp : Alive P) (hq : Alive Q)
    (hd : 0 ≤ d) (hb : 2*d ≤ 12.80036)
    (hl : ∀ t ∈ Set.Ioo (0:ℝ) 1, LowBlock d (blend P Q t)) :
    Rated d 0.925 gridWeight P Q := by
  intro t ht x
  have hk : Passive (responseForm d (blend P Q t)) :=
    (response_tested (hp.blend_all hq t).1 hd).passive
  exact (mul_le_mul_of_nonneg_right hb (hk.pos _)).trans
    (hk.diagonal (by norm_num) (by norm_num) (by norm_num) split_grid
      (fun i => min_le_right _ _) (hl t ht) x)

#print axioms grid_rating
end Response.SATModel.Field

module

public import Response.Regular.SlotNet
public import Response.Regular.OrdinaryMiddle
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]

def lineMass (k : ℝ) (a : V → C) (i : C) :=
  k * ((histogram a i:ℝ)/Fintype.card V)

theorem overlap_margins (k : ℝ) (a b : V → C) (i : C) :
    (∑ j, measuredOverlap k (jointMap a b) i j) = lineMass k a i ∧
    (∑ j, measuredOverlap k (jointMap a b) j i) = lineMass k b i := by
  simp only [measuredOverlap,lineMass,← Finset.mul_sum,← sum_div,← Nat.cast_sum]
  have l : (∑ j, histogram (jointMap a b) (i,j)) = histogram a i := by
    simp only [hist_sum,jointMap,Prod.mk.injEq]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : a v = i <;> simp [h]
  have r : (∑ j, histogram (jointMap a b) (j,i)) = histogram b i := by
    simp only [hist_sum,jointMap,Prod.mk.injEq]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : b v = i <;> simp [h]
  rw [l,r]
  exact ⟨rfl,rfl⟩

def hardOverlap (k : ℝ) (a b : V → Option C) (i j : C) :=
  measuredOverlap k (jointMap a b) (some i) (some j)

def liftsHard (a : V → Option C) (f : V → C) :=
  ∀ v i, a v = some i → f v = i

omit [Fintype C] in
theorem overlap_lift {a b : V → Option C} {f g : V → C}
    {k : ℝ} (hk : 0 ≤ k) (ha : liftsHard a f) (hb : liftsHard b g)
    (i j : C) :
    hardOverlap k a b i j ≤ measuredOverlap k (jointMap f g) i j ∧
    measuredOverlap k (jointMap f g) i j ≤ hardOverlap k a b i j +
      (lineMass k f i - lineMass k a (some i)) + (lineMass k g j - lineMass k b (some j)) := by
  let A := histogram (jointMap a b) (some i,some j)
  let X := histogram (jointMap f g) (i,j)
  have lo : A ≤ X := by
    unfold A X
    simp only [hist_sum,jointMap,Prod.mk.injEq]
    refine sum_le_sum fun v _ => ?_
    split
    next h => simp [ha v i h.1,hb v j h.2]
    next => omega
  have hi : X + histogram a (some i) + histogram b (some j) ≤
      A + histogram f i + histogram g j := by
    unfold A X
    simp only [hist_sum,jointMap,Prod.mk.injEq,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have l := ha v i
    have r := hb v j
    split_ifs <;> first | omega | grind
  have h : (X:ℝ) + histogram a (some i) + histogram b (some j) ≤
      (A:ℝ) + histogram f i + histogram g j := by exact_mod_cast hi
  constructor
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (Nat.cast_nonneg _)) hk
  · have e := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))) hk
    simp only [add_div,mul_add,A,X] at e
    unfold hardOverlap measuredOverlap lineMass
    linarith only [e]

end Response.Regular

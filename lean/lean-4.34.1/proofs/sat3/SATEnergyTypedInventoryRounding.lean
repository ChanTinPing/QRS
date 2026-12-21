module

public import SATEnergySplitHighDegreeWords
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Exact finite signed-word inventory rationalization. Floor the
variable-word frequencies and ceil the clause-word frequencies. Any
deficit in a signed socket type is filled by an allowed one-slot
variable word of that very type. -/
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Response.SATModel.EnergyBridge

variable {V C A : Type} [Fintype V] [Fintype C] [Fintype A]

def typedFloor (N : ℕ) (v : V→ℝ) (i : V) : ℕ := ⌊(N:ℝ)*v i⌋₊
def typedCeil (N : ℕ) (c : C→ℝ) (j : C) : ℕ := ⌈(N:ℝ)*c j⌉₊
def roundedLeftSlots (N : ℕ) (v : V→ℝ) (Vslots : V→A→ℕ) (a : A) : ℕ :=
  ∑ i,typedFloor N v i*Vslots i a
def roundedRightSlots (N : ℕ) (c : C→ℝ) (Cslots : C→A→ℕ) (a : A) : ℕ :=
  ∑ j,typedCeil N c j*Cslots j a
def typedSingletonDeficit (N : ℕ) (v : V→ℝ) (c : C→ℝ) (Vslots : V→A→ℕ) (Cslots : C→A→ℕ)
    (a : A) : ℕ := roundedRightSlots N c Cslots a - roundedLeftSlots N v Vslots a

def realLeftSlots (v : V→ℝ) (Vslots : V→A→ℕ) (a : A) : ℝ :=
  ∑ i,v i*(Vslots i a:ℝ)
def realRightSlots (c : C→ℝ) (Cslots : C→A→ℕ) (a : A) : ℝ :=
  ∑ j,c j*(Cslots j a:ℝ)

omit [Fintype A] [Fintype C] in
theorem typed_floor_slot_interval (N : ℕ) (v : V→ℝ) (Vslots : V→A→ℕ) (a : A)
    (hv : ∀ i,0≤v i) :
    (roundedLeftSlots N v Vslots a:ℝ) ≤ (N:ℝ)*realLeftSlots v Vslots a ∧
    (N:ℝ)*realLeftSlots v Vslots a ≤ (roundedLeftSlots N v Vslots a:ℝ)+(∑ i,Vslots i a:ℕ) := by
  unfold roundedLeftSlots realLeftSlots typedFloor
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) (hv i))) (by positivity)
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc,← add_one_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.lt_floor_add_one ((N:ℝ)*v i)).le) (by positivity)

omit [Fintype A] [Fintype V] in
theorem typed_ceil_slot_interval (N : ℕ) (c : C→ℝ) (Cslots : C→A→ℕ) (a : A)
    (hc : ∀ j,0≤c j) :
    (N:ℝ)*realRightSlots c Cslots a ≤ (roundedRightSlots N c Cslots a:ℝ) ∧
    (roundedRightSlots N c Cslots a:ℝ) ≤ (N:ℝ)*realRightSlots c Cslots a+(∑ j,Cslots j a:ℕ) := by
  unfold roundedRightSlots realRightSlots typedCeil
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc,← add_one_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hc j))).le)
      (by positivity)

omit [Fintype A] in
theorem typed_rounding_exact_sockets (N : ℕ) (v : V→ℝ) (c : C→ℝ)
    (Vslots : V→A→ℕ) (Cslots : C→A→ℕ)
    (hv : ∀ i,0≤v i) (hc : ∀ j,0≤c j) (he : ∀ a,realLeftSlots v Vslots a=realRightSlots c Cslots a) (a : A) :
    roundedLeftSlots N v Vslots a + typedSingletonDeficit N v c Vslots Cslots a =
      roundedRightSlots N c Cslots a ∧
    typedSingletonDeficit N v c Vslots Cslots a ≤ (∑ i,Vslots i a)+(∑ j,Cslots j a) := by
  have hV := typed_floor_slot_interval N v Vslots a hv
  have hC := typed_ceil_slot_interval N c Cslots a hc
  rw [he a] at hV
  have hM : roundedLeftSlots N v Vslots a ≤ roundedRightSlots N c Cslots a := by
    exact_mod_cast hV.1.trans hC.1
  unfold typedSingletonDeficit
  refine ⟨Nat.add_sub_of_le hM,?_⟩
  have hD : (roundedRightSlots N c Cslots a : ℝ) ≤ (roundedLeftSlots N v Vslots a : ℝ) +
      ((∑ i,Vslots i a : ℕ):ℝ)+((∑ j,Cslots j a : ℕ):ℝ) := by
    linarith only [hV.2,hC.2]
  have hD' : roundedRightSlots N c Cslots a ≤ roundedLeftSlots N v Vslots a +
      ((∑ i,Vslots i a)+(∑ j,Cslots j a)) := by
    rw [← add_assoc]
    exact_mod_cast hD
  exact Nat.sub_le_iff_le_add'.mpr hD'

theorem typed_rounding_extra_rows_bound (N : ℕ) (v : V→ℝ) (c : C→ℝ)
    (Vslots : V→A→ℕ) (Cslots : C→A→ℕ)
    (hv : ∀ i,0≤v i) (hc : ∀ j,0≤c j) (he : ∀ a,realLeftSlots v Vslots a=realRightSlots c Cslots a) :
    (∑ a,typedSingletonDeficit N v c Vslots Cslots a) ≤
      ∑ a,((∑ i,Vslots i a)+(∑ j,Cslots j a)) :=
  Finset.sum_le_sum (fun a _ => (typed_rounding_exact_sockets N v c Vslots Cslots hv hc he a).2)

#print axioms typed_rounding_exact_sockets
#print axioms typed_rounding_extra_rows_bound
end Response.SATModel.EnergyBridge

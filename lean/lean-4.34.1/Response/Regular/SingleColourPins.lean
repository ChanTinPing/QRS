module

public import Response.Regular.PinTail
public import Mathlib.Data.Fintype.Option
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A : Type*} [DecidableEq ι] [DecidableEq A]

abbrev PinCode (ι : Type*) := Option (Option ι)

def codeMass (R U : Finset A) (c : A) (D : Finset ι) : PinCode ι → ℝ
  | none => 1
  | some none => if c ∈ R ∧ D = ∅ then -1 else 0
  | some (some i) => if c ∈ U ∧ D = {i} then 1 else 0

def pinDifference (f : Bool → ℝ) (b : Bool) := if b then f true - f false else f false

def pinFlag (w : PinCode ι) (i : ι) := decide (w = some (some i))

variable [Fintype ι]

theorem single_colour_pins (R U : Finset A) (c : A) (D : Finset ι) (f : ι → Bool → ℝ) :
    (∑ w : PinCode ι, codeMass R U c D w *
      ∏ i ∈ D, pinDifference (f i) (pinFlag w i)) =
    (if c ∈ R ∧ D = ∅ then 0 else 1) *
      ∏ i ∈ D, f i (decide (c ∈ U ∧ D = {i})) := by
  rw [Fintype.sum_option,Fintype.sum_option]
  by_cases h : D = ∅
  · simp [h,codeMass]
    split <;> norm_num
  by_cases u : ∃ j, c ∈ U ∧ D = {j}
  · obtain ⟨j,m,rfl⟩ := u
    simp only [codeMass,m,true_and,Finset.singleton_inj,Finset.prod_singleton,
      Finset.singleton_ne_empty,and_false,↓reduceIte,zero_mul,zero_add,one_mul,ite_mul,
      Finset.sum_ite_eq,Finset.mem_univ]
    simp [pinDifference,pinFlag]
  · push Not at u
    have e (j) : ¬(c ∈ U ∧ D = {j}) := fun a => u j a.1 a.2
    simp [codeMass,h,e,pinDifference,pinFlag]

end Response.Regular

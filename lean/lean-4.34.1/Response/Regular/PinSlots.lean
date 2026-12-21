module

public import Response.Regular.AllColourPins
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

def codeSign (R U : Finset A) (c : A) : PinCode ι → ℝ
  | none => 1
  | some none => if c ∈ R then -1 else 0
  | some (some _) => if c ∈ U then 1 else 0

def codeAt (c : A) (i : ι) (b : A) : PinCode ι → ℝ
  | none => 1
  | some j => if b = c ↔ j = some i then 1 else 0

def pinSlots (w : A → PinCode ι) (i : ι) (b : A) := ∏ c, codeAt c i b (w c)

def pinSign (R U : Finset A) (w : A → PinCode ι) := ∏ c, codeSign R U c (w c)

theorem pin_slots_factor (R U : Finset A) (x : ι → A) (w : A → PinCode ι) :
    (∏ c, codeMass R U c (colourSlots x c) (w c)) =
    pinSign R U w * ∏ i, pinSlots w i (x i) := by
  have e (c : A) (j : Option ι) :
      (∏ i, codeAt c i (x i) (some j)) =
        if colourSlots x c = j.toFinset then 1 else 0 := by
    have g (i : ι) : i ∈ j.toFinset ↔ j = some i := by cases j <;> simp [eq_comm]
    split
    next h =>
      refine Finset.prod_eq_one fun i _ => ?_
      have m : i ∈ colourSlots x c ↔ j = some i := h ▸ g i
      simp only [colourSlots,Finset.mem_filter,Finset.mem_univ,true_and] at m
      exact ite_eq_left m
    next h =>
      have f : ∃ i, ¬ (x i = c ↔ j = some i) := by
        by_contra! y
        exact h (Finset.ext fun i => by simp [colourSlots,g,y i])
      obtain ⟨i,v⟩ := f
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right v)
  unfold pinSign pinSlots
  rw [Finset.prod_comm (f:=fun i c => codeAt c i (x i) (w c)),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  cases w c with
  | none => simp [codeMass,codeAt,codeSign]
  | some j =>
    rw [e]
    cases j with
    | none =>
      change (if c ∈ R ∧ colourSlots x c = ∅ then (-1:ℝ) else 0) =
        (if c ∈ R then -1 else 0) * (if colourSlots x c = ∅ then 1 else 0)
      split_ifs <;> first | norm_num1; done | tauto
    | some i =>
      change (if c ∈ U ∧ colourSlots x c = {i} then (1:ℝ) else 0) =
        (if c ∈ U then 1 else 0) * (if colourSlots x c = {i} then 1 else 0)
      split_ifs <;> first | norm_num1; done | tauto

end Response.Regular

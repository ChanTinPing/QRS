module

public import TrueFourCycleEffectiveMixedNeutralScalarCharges
public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Relative perturbation of a positive ordinary word. No division by a
possibly zero entry is used. -/
theorem effective_positive_word_relative_perturbation {I : Type*}
    (s : Finset I) (a b : I→ℝ) {δ : ℝ} (hδ : 0≤δ)
    (ha : ∀ i∈s,0≤a i) (hb : ∀ i∈s,0≤b i)
    (h : ∀ i∈s,|a i-b i|≤δ*b i) :
    |(∏ i∈s,a i)-(∏ i∈s,b i)|≤((1+δ)^s.card-1)*(∏ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    have ha' (i) (hi : i∈s) := ha i (mem_insert_of_mem hi)
    have hb' (i) (hi : i∈s) := hb i (mem_insert_of_mem hi)
    have h' (i) (hi : i∈s) := h i (mem_insert_of_mem hi)
    have hj : j∈insert j s := Finset.mem_insert_self _ _
    have haj : 0≤a j := ha j hj
    have hbj : 0≤b j := hb j hj
    have hP : 0≤∏ i∈s,b i := Finset.prod_nonneg hb'
    have hK : 0≤(1+δ)^s.card-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hu : a j≤(1+δ)*b j := by linarith [(abs_le.mp (h j hj)).2]
    rw [Finset.prod_insert hjs,Finset.prod_insert hjs,Finset.card_insert_of_not_mem hjs]
    calc
      _ = |a j*((∏ i∈s,a i)-(∏ i∈s,b i))+(a j-b j)*(∏ i∈s,b i)| := by congr 1; ring
      _ ≤ a j* |(∏ i∈s,a i)-(∏ i∈s,b i)|+|a j-b j| *(∏ i∈s,b i) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_mul,abs_of_nonneg haj,abs_of_nonneg hP]
      _ ≤ ((1+δ)*b j)*(((1+δ)^s.card-1)*(∏ i∈s,b i))+(δ*b j)*(∏ i∈s,b i) :=
        add_le_add (mul_le_mul hu (ih ha' hb' h') (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (h j hj) hP)
      _ = _ := by rw [pow_succ]; ring

/-- The center uses a survival deficit, not a multiplicative comparison
for the deficit. The bound remains useful at zero elapsed time. -/
theorem effective_spoke_centre_relative_perturbation {x y x' y' δ : ℝ}
    (hδ : 0≤δ) (hx : 0≤x) (hy' : 0≤y') (hy₁ : y'≤1)
    (hX : |x'-x|≤δ*x) (hY : |y'-y|≤δ*y) (hyU : y≤1) :
    |x'*(1-y')-x*(1-y)|≤2*δ*x := by
  have hP : 0≤1-y' := sub_nonneg.mpr hy₁
  calc
    _ = |(x'-x)*(1-y')+x*(y-y')| := by congr 1; ring
    _ ≤ |x'-x| *(1-y')+x* |y'-y| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg hx,abs_sub_comm y y']
    _ ≤ δ*x*1+x*(δ*1) :=
      add_le_add (mul_le_mul hX (by linarith) hP (mul_nonneg hδ hx))
        (mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_left hyU hδ)) hx)
    _ = _ := by ring

#print axioms effective_positive_word_relative_perturbation
#print axioms effective_spoke_centre_relative_perturbation
end
end JSP960.TrueFourCycle


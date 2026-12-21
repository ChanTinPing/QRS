module

public import Response.SATModel.Cube
public import Response.SATModel.Orbit
@[expose] public section

/-!
Each signed name has at most one active soft charge. A new Bernoulli cue
turns on its bit, leaving an existing charge alone. The capped update
therefore needs only one survival probability per literal.
-/

noncomputable section
namespace Response.SATModel.Upper
open Finset MeasureTheory
open ER (UnitInterval)
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Mask (I : Type) := I → Bool
abbrev Profile (I : Type) := I → UnitInterval

def mass (x : UnitInterval) (b : Bool) : ℝ := if b then 1-x.val else x.val

theorem mass_nn (x : UnitInterval) (b : Bool) : 0 ≤ mass x b := by
  cases b
  · exact x.property.1
  · exact sub_nonneg.mpr x.property.2

def marks (A : Profile I) : Mix (Mask I) where
  w σ := ∏ i, mass (A i) (σ i)
  nn _ := prod_nonneg (fun _ _ => mass_nn _ _)
  total := by
    rw [← Fintype.prod_sum (fun i b => mass (A i) b)]
    simp [mass]

def mark (A : Profile I) (i : I) (z : UnitInterval) : Profile I :=
  Function.update A i ⟨A i * (1 - (z:ℝ)),
    mul_nonneg (A i).property.1 (sub_nonneg.mpr z.property.2),
    (mul_le_of_le_one_right (A i).property.1 (sub_le_self _ z.property.1)).trans
      (A i).property.2⟩

def switchOn (i : I) (σ : Mask I) : Mask I := Function.update σ i true

private theorem bitsum (i : I) (f : Mask I → ℝ) :
    ∑ σ, f σ = ∑ τ : {j // j ≠ i} → Bool,
      (f ((Equiv.piSplitAt i (fun _ => Bool)).symm (true,τ)) +
       f ((Equiv.piSplitAt i (fun _ => Bool)).symm (false,τ))) := by
  rw [← (Equiv.piSplitAt i (fun _ => Bool)).symm.sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]

theorem mark_mean (A : Profile I) (i : I) (z : UnitInterval) (f : Mask I → ℝ) :
    (marks (mark A i z)).mean f = (marks A).mean
      (fun σ => (1-z.val)*f σ + z.val*f (switchOn i σ)) := by
  let e := (Equiv.piSplitAt i (fun _ => Bool)).symm
  unfold Mix.mean
  rw [bitsum i,bitsum i (fun σ => (marks A).w σ * _)]
  apply sum_congr rfl
  intro τ _
  have hs (b : Bool) : switchOn i (e (b,τ)) = e (true,τ) := by
    funext j
    by_cases h : j = i
    · subst j; simp [switchOn,e,Equiv.piSplitAt]
    · simp [switchOn,e,Equiv.piSplitAt,h]
  let r := ∏ j ∈ univ.erase i, mass (A j) (e (false,τ) j)
  have hm (B : Profile I) (h : ∀ j, j ≠ i → B j = A j) (b : Bool) :
      (marks B).w (e (b,τ)) = mass (B i) b * r := by
    change ∏ j, mass (B j) (e (b,τ) j) = _
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [e,Equiv.piSplitAt]
    apply prod_congr rfl
    intro j hj
    have hj' := (mem_erase.mp hj).1
    simp [h j hj',e,Equiv.piSplitAt,hj']
  have he := hm (mark A i z) (by intro j h; simp [mark,h])
  have ho := hm A (by simp)
  simp only [show (Equiv.piSplitAt i (fun _ => Bool)).symm = e from rfl,he,ho,hs]
  simp only [mass,mark,Function.update_self,ite_true,Bool.false_eq_true,ite_false]
  ring

def clear (I : Type) : Profile I := fun _ => ⟨1,Set.right_mem_Icc.mpr zero_le_one⟩

theorem clear_mean (f : Mask I → ℝ) :
    (marks (clear I)).mean f = f (fun _ => false) := by
  unfold Mix.mean
  rw [sum_eq_single (fun _ => false)]
  · simp [marks,mass,clear]
  · intro σ _ h
    have he : ∃ i, σ i ≠ false := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := he
    have hh : mass ((clear I) i) (σ i) = 0 := by simp [mass,clear,hi]
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hh) _
  · simp

theorem marks_cont (f : Mask I → ℝ) : Continuous fun A : Profile I => (marks A).mean f := by
  unfold Mix.mean
  apply continuous_finsetSum
  intro σ _
  apply Continuous.mul _ continuous_const
  change Continuous (fun A : Profile I => ∏ i, mass (A i) (σ i))
  apply continuous_finsetProd
  intro i _
  cases h : σ i <;> simp [mass] <;> fun_prop

omit [Fintype I] in
theorem mark_cont (i : I) :
    Continuous fun p : Profile I × UnitInterval => mark p.1 i p.2 := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simp only [mark,Function.update_self]; fun_prop
  · simp only [mark,Function.update_of_ne h]; fun_prop

variable {n : ℕ}

theorem factor (A : Profile (Lit n)) (f : Fin n → (Bool → Bool) → ℝ) :
    (marks A).mean (fun σ => ∏ i, f i (fun b => σ (i,b))) =
      ∏ i, (marks (fun b => A (i,b))).mean (f i) := by
  let e := Equiv.curry (Fin n) Bool Bool
  unfold Mix.mean
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ ?_
  intro σ
  change (∏ l : Lit n, mass (A l) (σ l)) * _ = _
  rw [Fintype.prod_prod_type,← prod_mul_distrib]
  rfl

#print axioms mark_mean
#print axioms factor

end Response.SATModel.Upper

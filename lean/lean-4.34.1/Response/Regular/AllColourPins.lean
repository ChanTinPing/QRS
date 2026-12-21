module

public import Response.Regular.SingleColourPins
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

def colourSlots (x : ι → A) (c : A) := Finset.univ.filter fun i => x i = c

def singletonAt (U : Finset A) (x : ι → A) (i : ι) :=
  decide (x i ∈ U ∧ colourSlots x (x i) = {i})

theorem all_colours_pins (R U : Finset A) (x : ι → A) (f : ι → Bool → ℝ) :
    (∑ w : A → PinCode ι, (∏ c, codeMass R U c (colourSlots x c) (w c)) *
      ∏ i, pinDifference (f i) (pinFlag (w (x i)) i)) =
    (if R ⊆ Finset.univ.image x then 1 else 0) *
      ∏ i, f i (singletonAt U x i) := by
  have h := Fintype.prod_sum (fun c (v : PinCode ι) =>
    codeMass R U c (colourSlots x c) v *
      ∏ i ∈ colourSlots x c, pinDifference (f i) (pinFlag v i))
  simp_rw [single_colour_pins,Finset.prod_mul_distrib] at h
  have m : (∏ c, if c ∈ R ∧ colourSlots x c = ∅ then (0:ℝ) else 1) =
      if R ⊆ Finset.univ.image x then 1 else 0 := by
    split
    next a =>
      apply Finset.prod_eq_one
      intro c _
      refine ite_eq_right fun e => ?_
      obtain ⟨i,_,g⟩ := Finset.mem_image.mp (a e.1)
      have : i ∈ colourSlots x c := by simp [colourSlots,g]
      simp [e.2] at this
    next a =>
      obtain ⟨c,u,v⟩ := Finset.not_subset.mp a
      have t : colourSlots x c = ∅ := by
        ext i
        simp only [colourSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun g => v (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,g⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_left ⟨u,t⟩)
  have j (g : A → ι → ℝ) :
      (∏ c, ∏ i ∈ colourSlots x c, g c i) = ∏ i, g (x i) i := by
    rw [← Finset.prod_fiberwise Finset.univ x (fun i => g (x i) i)]
    exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun i hi =>
      by rw [(Finset.mem_filter.mp hi).2]
  rw [m] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact Finset.sum_congr rfl fun w _ => congrArg (fun t => _ * t)
      (j (fun c i => pinDifference (f i) (pinFlag (w c) i))).symm
  · exact congrArg (fun t => _ * t)
      (j (fun c i => f i (decide (c ∈ U ∧ colourSlots x c = {i}))))

end Response.Regular

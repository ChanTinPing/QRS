module

public import BookPrivateCavitySameMStaticRootSeparation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {X T : Type*} [Fintype X]

noncomputable def finiteWeightedMean (mass : X→ℝ) (f : X→ℝ) : ℝ := ∑ x,mass x*f x

theorem finiteWeightedMean_sum (mass : X→ℝ) (T₀ : Finset T) (g : T→X→ℝ) :
    finiteWeightedMean mass (fun x=>∑ t∈T₀,g t x)=
      ∑ t∈T₀,finiteWeightedMean mass (g t) := by
  unfold finiteWeightedMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem finiteWeightedMean_count_sq (mass : X→ℝ) (T₀ : Finset T) (g : T→X→ℝ) :
    finiteWeightedMean mass (fun x=>(∑ t∈T₀,g t x)^2)=
      ∑ i∈T₀,∑ j∈T₀,finiteWeightedMean mass (fun x=>g i x*g j x) := by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,finiteWeightedMean_sum]

theorem finiteWeightedMean_centered_sq (mass : X→ℝ) (hMass : (∑ x,mass x)=1)
    (f : X→ℝ) (z : ℝ) :
    finiteWeightedMean mass (fun x=>(f x-z)^2)=
      finiteWeightedMean mass (fun x=>f x^2)-2*z*finiteWeightedMean mass f+z^2 := by
  unfold finiteWeightedMean
  calc
    _ = ∑ x,(mass x*f x^2-2*z*(mass x*f x)+mass x*z^2) :=
      Finset.sum_congr rfl fun x _=>by ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hMass,one_mul]

/-- Direct finite L2-to-L1 conversion on a probability mass. -/
theorem finiteWeightedMean_abs_bound (mass : X→ℝ) (h0 : ∀ x,0≤mass x)
    (hMass : (∑ x,mass x)=1) (f : X→ℝ) :
    finiteWeightedMean mass (fun x=>|f x|) ≤
      Real.sqrt (finiteWeightedMean mass (fun x=>f x^2)) := by
  let m := finiteWeightedMean mass (fun x=>|f x|)
  have h0m : 0≤m := Finset.sum_nonneg fun x _=>mul_nonneg (h0 x) (abs_nonneg _)
  have h0v : 0≤finiteWeightedMean mass (fun x=>f x^2) :=
    Finset.sum_nonneg fun x _=>mul_nonneg (h0 x) (sq_nonneg _)
  have h := (finiteWeightedMean_centered_sq mass hMass (fun x=>|f x|) m)
  have hp : 0≤finiteWeightedMean mass (fun x=>(|f x|-m)^2) :=
    Finset.sum_nonneg fun x _=>mul_nonneg (h0 x) (sq_nonneg _)
  rw [h] at hp
  simp_rw [sq_abs] at hp
  have hh : m^2 ≤ finiteWeightedMean mass (fun x=>f x^2) := by
    change 0≤finiteWeightedMean mass (fun x=>f x^2)-2*m*m+m^2 at hp
    linarith
  have hs := Real.sq_sqrt h0v
  by_contra! hn
  have hnm : Real.sqrt (finiteWeightedMean mass (fun x=>f x^2))<m := hn
  have hs0 : 0≤Real.sqrt (finiteWeightedMean mass (fun x=>f x^2)) := Real.sqrt_nonneg _
  have hpos := mul_pos (sub_pos.mpr hnm)
    (show 0<m+Real.sqrt (finiteWeightedMean mass (fun x=>f x^2)) by linarith)
  nlinarith only [hs,hh,hpos]

end JSP960.BookPrivateCavity.SameM

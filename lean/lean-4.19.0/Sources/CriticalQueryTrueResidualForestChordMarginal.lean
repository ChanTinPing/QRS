module

public import CriticalQueryTrueResidualForestChordLeading
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- Normalizing an actual mark/branch partition function does not introduce
a first-order bias: its squared deviation from the uniform law is its
variance divided by the square of its own mean. -/
theorem forest_normalized_mark_l2 (H : Finset X) (u B : X→ℝ)
    (hu : ∑ x∈H,u x=1) (hmean : 1/2≤forestExpect H u B) :
    forestL2 H u (fun x=>B x/forestExpect H u B-1) ≤
      2*forestL2 H u (fun x=>B x-1) := by
  let m := forestExpect H u B
  change 1/2≤m at hmean
  have hm : 0<m := by linarith
  have hvar : forestExpect H u (fun x=>(B x-m)^2) =
      forestExpect H u (fun x=>(B x-1)^2)-(m-1)^2 := by
    have hi : ∀ x, u x*(B x-m)^2 =
        u x*(B x-1)^2+2*(1-m)*(u x*B x)+(m^2-1)*u x := by
      intro x
      ring
    unfold forestExpect
    simp only [hi,sum_add_distrib,←mul_sum,hu]
    change _ + 2*(1-m)*m + (m^2-1)*1 = _ - _
    ring
  have hcomp : forestL2 H u (fun x=>B x-m) ≤ forestL2 H u (fun x=>B x-1) := by
    unfold forestL2
    apply Real.sqrt_le_sqrt
    rw [hvar]
    linarith [sq_nonneg (m-1)]
  have hs : ∀ x, (B x/m-1)^2=m⁻¹^2*(B x-m)^2 := by
    intro x
    field_simp
  change forestL2 H u (fun x=>B x/m-1) ≤ _
  have hf : forestL2 H u (fun x=>B x/m-1) =
      m⁻¹*forestL2 H u (fun x=>B x-m) := by
    unfold forestL2 forestExpect
    have hS : (∑ x∈H,u x*(B x/m-1)^2) = m⁻¹^2 * (∑ x∈H,u x*(B x-m)^2) := by
      rw [mul_sum]
      exact sum_congr rfl (fun x _=>by rw [hs]; ring)
    rw [hS]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rw [hf]
  have hi : m⁻¹≤2 := by
    rw [inv_eq_one_div,div_le_iff₀ hm]
    linarith
  exact mul_le_mul hi hcomp (Real.sqrt_nonneg _) (by norm_num)


/-- A marked root has one degree-power factor and one normalized boundary
message per branch. The genuine normalizer is retained. -/
theorem forest_product_mark_l2 (H : Finset X) (u : X→ℝ) (s : Finset I)
    (v : I→X→ℝ) (d : X→ℝ) (T : ℝ)
    (hT : 0≤T) (hu0 : ∀ x∈H,0≤u x) (hu : ∑ x∈H,u x=1)
    (hsize : ∀ x∈H, |d x|+∑ i∈s,|v i x|≤T)
    (hsmall : T+Real.exp T*T^2≤1/2) :
    let B := fun x=>(1+d x)*∏ i∈s,(1+v i x)
    forestL2 H u (fun x=>B x/forestExpect H u B-1) ≤
      2*(1+Real.exp T*T)*(forestL2 H u d+∑ i∈s,forestL2 H u (v i)) := by
  classical
  dsimp only
  apply (forest_normalized_mark_l2 H u _ hu
    (forest_degree_product_mean_floor H u s v d T hu0 hu hsize hsmall)).trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (forest_degree_product_l2 H u s v d T hT hu0 hsize)
      (by norm_num : (0:ℝ)≤2)

end
end JSP960.CriticalQuery.FixedSample

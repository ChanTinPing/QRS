module

public import SATMidScale
@[expose] public section

/-! At any strictly contracted radius, the real moment rays are uniformly
Lipschitz in the posterior coordinate, including at zero. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open scoped RealInnerProductSpace

private theorem inverse_cube (x y : ℝ) (hx : 1-x*x ≠ 0) (hy : 1-y*y ≠ 0)
    (hz : 1-x*y ≠ 0) :
    let a := (1-x*x)⁻¹
    let b := (1-y*y)⁻¹
    let c := (1-x*y)⁻¹
    a^3+b^3-2*c^3 =
      (3*c^2*((1+x*y)*a*b*c)+(a+2*c)*(x*a*c)^2+(b+2*c)*(y*b*c)^2)*(x-y)^2 := by
  intro a b c
  have ha : (1-x*x)*a = 1 := mul_inv_cancel₀ hx
  have hb : (1-y*y)*b = 1 := mul_inv_cancel₀ hy
  have hc : (1-x*y)*c = 1 := mul_inv_cancel₀ hz
  have hu : a-c = (x-y)*(x*a*c) := by
    linear_combination c * ha - a * hc
  have hv : b-c = (y-x)*(y*b*c) := by
    linear_combination c * hb - b * hc
  have hs : a+b-2*c = (x-y)^2*((1+x*y)*a*b*c) := by
    have hd : x*a-y*b = (x-y)*(1+x*y)*a*b := by
      linear_combination y*b * ha - x*a * hb
    linear_combination hu + hv + (x-y)*c * hd
  rw [show a^3+b^3-2*c^3 = 3*c^2*(a+b-2*c)+(a+2*c)*(a-c)^2+(b+2*c)*(b-c)^2 by ring,
    hs,hu,hv]
  ring

private def quotient (x y : ℝ) : ℝ :=
  let a := (1-x*x)⁻¹
  let b := (1-y*y)⁻¹
  let c := (1-x*y)⁻¹
  2*b*(3*c^2*((1+x*y)*a*b*c)+(a+2*c)*(x*a*c)^2+(b+2*c)*(y*b*c)^2)

private theorem distance_sq (x y : Param) :
    ‖atom (y,x) - atom (y,y)‖^2 = quotient x.val y.val * (x.val-y.val)^2 := by
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    atom_inner,atom_inner,atom_inner]
  have hh := inverse_cube x.val y.val (sub_pos.mpr (pair_lt x x)).ne'
    (sub_pos.mpr (pair_lt y y)).ne' (sub_pos.mpr (pair_lt x y)).ne'
  unfold quotient
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  dsimp only at hh
  linear_combination 2*(1-y.val*y.val)⁻¹ * hh

private theorem quotient_bound (b : Factor) (hb : b.val < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Param,
      quotient (shrink b x).val (shrink b y).val ≤ C := by
  let f (x : ER.UnitInterval) : Param := ⟨b.val*x.val,mul_nonneg b.property.1 x.property.1,
    (mul_le_of_le_one_right b.property.1 x.property.2).trans_lt hb⟩
  let q (z : Input) := quotient (f z.1).val (f z.2).val
  have hc : Continuous q := by
    have hf : Continuous (fun x => (f x).val) := by unfold f; fun_prop
    have h₁ : Continuous (fun z : Input => (f z.1).val) := hf.comp continuous_fst
    have h₂ : Continuous (fun z : Input => (f z.2).val) := hf.comp continuous_snd
    have h11 : Continuous (fun z : Input => 1 - (f z.1).val * (f z.1).val) :=
      continuous_const.sub (h₁.mul h₁)
    have h22 : Continuous (fun z : Input => 1 - (f z.2).val * (f z.2).val) :=
      continuous_const.sub (h₂.mul h₂)
    have h12 : Continuous (fun z : Input => 1 - (f z.1).val * (f z.2).val) :=
      continuous_const.sub (h₁.mul h₂)
    have ha : Continuous (fun z : Input => (1-(f z.1).val*(f z.1).val)⁻¹) :=
      h11.inv₀ (fun z => (sub_pos.mpr (pair_lt (f z.1) (f z.1))).ne')
    have hd : Continuous (fun z : Input => (1-(f z.2).val*(f z.2).val)⁻¹) :=
      h22.inv₀ (fun z => (sub_pos.mpr (pair_lt (f z.2) (f z.2))).ne')
    have he : Continuous (fun z : Input => (1-(f z.1).val*(f z.2).val)⁻¹) :=
      h12.inv₀ (fun z => (sub_pos.mpr (pair_lt (f z.1) (f z.2))).ne')
    simp only [q,quotient]
    fun_prop
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨|q z|,abs_nonneg _,fun x y => ?_⟩
  let u : Input := (⟨x.val,x.property.1,x.property.2.le⟩,⟨y.val,y.property.1,y.property.2.le⟩)
  exact (hz (Set.mem_univ u)).trans (le_abs_self _)

theorem atom_lipschitz (b : Factor) (hb : b.val < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Place,
      ‖atom (damp b r) - atom (damp b (r.1,r.1))‖ ≤ C * |r.2.val-r.1.val| := by
  obtain ⟨C,hC,he⟩ := quotient_bound b hb
  refine ⟨Real.sqrt C * b.val,mul_nonneg (Real.sqrt_nonneg _) b.property.1,fun r => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) b.property.1) (abs_nonneg _))
  rw [damp,damp,distance_sq,mul_pow,mul_pow,Real.sq_sqrt hC,sq_abs]
  apply (mul_le_mul_of_nonneg_right (he r.2 r.1) (sq_nonneg _)).trans_eq
  simp only [shrink]
  ring

theorem damped (r : Place) :
    ∃ (b : Factor) (s : Place), b.val < 1 ∧ atom r = (dilate b).act (atom s) := by
  let u := max r.1.val r.2.val
  have hu : u < 1 := max_lt r.1.property.2 r.2.property.2
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  have h₁ := (le_max_left r.1.val r.2.val).trans_lt hb
  have h₂ := (le_max_right r.1.val r.2.val).trans_lt hb
  have hp := r.1.property.1.trans_lt h₁
  let t : Factor := ⟨b,hp.le,hb'.le⟩
  let x : Param := ⟨r.1.val/b,div_nonneg r.1.property.1 hp.le,(div_lt_one hp).mpr h₁⟩
  let y : Param := ⟨r.2.val/b,div_nonneg r.2.property.1 hp.le,(div_lt_one hp).mpr h₂⟩
  refine ⟨t,(x,y),hb',?_⟩
  rw [dilate_atom]
  exact congrArg atom (Prod.ext (Subtype.ext (mul_div_cancel₀ _ hp.ne').symm)
    (Subtype.ext (mul_div_cancel₀ _ hp.ne').symm))

end Response.SATSign.Middle

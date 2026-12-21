module

public import SATNullSchurThreeTail
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section

/-! Convexity of the order-three Schur response after dividing out the
cubic factor. -/

noncomputable section
namespace Response.SATSign
open Set MeasureTheory Filter

private structure ConvexIncreasingOn (S : Set ℝ) (f : ℝ→ℝ) : Prop where
  convex : ConvexOn ℝ S f
  mono : MonotoneOn f S
  nonneg (y : ℝ) (hy : y∈S) : 0≤f y

private theorem ConvexIncreasingOn.mul {S : Set ℝ} {f g : ℝ→ℝ}
    (hf : ConvexIncreasingOn S f) (hg : ConvexIncreasingOn S g) :
    ConvexIncreasingOn S (fun y=>f y*g y) :=
  ⟨hf.convex.mul hg.convex (fun x hx => hf.nonneg x hx) (fun x hx => hg.nonneg x hx)
      (hf.mono.monovaryOn hg.mono),
    fun _ hy _ hz h => mul_le_mul (hf.mono hy hz h) (hg.mono hy hz h) (hg.nonneg _ hy) (hf.nonneg _ hz),
    fun y hy=>mul_nonneg (hf.nonneg y hy) (hg.nonneg y hy)⟩

private theorem ConvexIncreasingOn.pow {S : Set ℝ} {f : ℝ→ℝ}
    (hf : ConvexIncreasingOn S f) (n : ℕ) : ConvexIncreasingOn S (fun y=>f y^n) :=
  ⟨hf.convex.pow (fun x hx=>hf.nonneg x hx) n,fun _ hy _ hz h=>pow_le_pow_left₀ (hf.nonneg _ hy) (hf.mono hy hz h) n,
    fun y hy=>pow_nonneg (hf.nonneg y hy) n⟩

private theorem ConvexIncreasingOn.scale {S : Set ℝ} {f : ℝ→ℝ} (hf : ConvexIncreasingOn S f)
    {c : ℝ} (hc : 0≤c) : ConvexIncreasingOn S (fun y=>c*f y) :=
  ⟨ConvexOn.smul hc hf.convex,fun _ hy _ hz h=>mul_le_mul_of_nonneg_left (hf.mono hy hz h) hc,
    fun y hy=>mul_nonneg hc (hf.nonneg y hy)⟩

private abbrev schurDomain := Ico (0:ℝ) 1

private theorem reciprocal_increasing_convex {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    ConvexIncreasingOn schurDomain (fun y=>(1-y*v)⁻¹) := by
  let d (y : ℝ) := 1-y*v
  have hD (y : ℝ) (hy : y∈schurDomain) : 0<d y :=
    sub_pos.mpr ((mul_le_of_le_one_right hy.1 hv.2).trans_lt hy.2)
  refine ⟨⟨convex_Ico _ _,?_⟩,?_,fun y hy=>inv_nonneg.mpr (hD y hy).le⟩
  · intro y hy z hz a b ha hb hab
    have hyz := (convex_Ico (0:ℝ) 1) hy hz ha hb hab
    simp only [smul_eq_mul] at hyz ⊢
    change (d (a*y+b*z))⁻¹≤a*(d y)⁻¹+b*(d z)⁻¹
    have hDy := hD y hy
    have hDz := hD z hz
    have hDa := hD _ hyz
    have hb' : b=1-a := by linarith only [hab]
    have hLin : d (a*y+b*z)=a*d y+b*d z := by
      unfold d
      rw [hb']
      ring
    have hEq : a*(d y)⁻¹+b*(d z)⁻¹-(d (a*y+b*z))⁻¹ =
        a*b*(d y-d z)^2/(d y*d z*d (a*y+b*z)) := by
      field_simp [hDy.ne',hDz.ne',hDa.ne']
      rw [hLin,hb']
      ring
    have hN := div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (d y-d z)))
      (mul_nonneg (mul_nonneg hDy.le hDz.le) hDa.le)
    linarith only [hEq,hN]
  · intro y hy z hz hyz
    apply (inv_le_inv₀ (hD y hy) (hD z hz)).mpr
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hyz hv.1) 1

private def shapeThree (z : ℝ) : ℝ := z^3*nullSchurP₃ z

private theorem shapeThree_deriv (z : ℝ) :
    deriv shapeThree z=0.75*z^2+4.64*z^3-2.6*z^4+0.66*z^5 := by
  unfold shapeThree nullSchurP₃
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,
    deriv_fun_pow,deriv_div_const,deriv_const,deriv_const_mul_id,deriv_id'']
  ring

private theorem shapeThree_deriv_eq :
    deriv shapeThree=fun z=>0.75*z^2+4.64*z^3-2.6*z^4+0.66*z^5 :=
  funext shapeThree_deriv

private theorem shapeThree_deriv2 (z : ℝ) :
    deriv (deriv shapeThree) z=1.5*z+13.92*z^2-10.4*z^3+3.3*z^4 := by
  rw [shapeThree_deriv_eq]
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,
    deriv_const,deriv_id'']
  ring

private theorem shapeThree_increasing_convex : ConvexIncreasingOn (Icc (0:ℝ) 1) shapeThree := by
  have h : ContDiff ℝ ⊤ shapeThree := by unfold shapeThree nullSchurP₃; fun_prop
  have hD : ContDiff ℝ ⊤ (deriv shapeThree) := by rw [shapeThree_deriv_eq]; fun_prop
  refine ⟨convexOn_of_deriv2_nonneg (convex_Icc _ _) h.continuous.continuousOn
    (h.differentiable (by simp)).differentiableOn (hD.differentiable (by simp)).differentiableOn ?_,
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.continuous.continuousOn
      (h.differentiable (by simp)).differentiableOn ?_,?_⟩
  · intro z hz
    have hz' := interior_subset hz
    change 0≤deriv (deriv shapeThree) z
    rw [shapeThree_deriv2]
    have hCube : z^3≤z^2 := by rw [pow_succ z 2]; exact mul_le_of_le_one_right (sq_nonneg z) hz'.2
    nlinarith only [hz'.1,sq_nonneg z,hCube,pow_nonneg hz'.1 4]
  · intro z hz
    have hz' := interior_subset hz
    rw [shapeThree_deriv]
    have hFourth : z^4≤z^3 := by rw [pow_succ z 3]; exact mul_le_of_le_one_right (pow_nonneg hz'.1 3) hz'.2
    nlinarith only [sq_nonneg z,hFourth,pow_nonneg hz'.1 3,pow_nonneg hz'.1 5]
  · intro z hz
    have hSquare : z^2≤z := by rw [pow_two]; exact mul_le_of_le_one_right hz.1 hz.2
    have hP : 0≤nullSchurP₃ z := by
      unfold nullSchurP₃
      nlinarith only [hz.1,hSquare,pow_nonneg hz.1 3]
    exact mul_nonneg (pow_nonneg hz.1 3) hP

private theorem compose_convex_increasing {S T : Set ℝ} {f g : ℝ→ℝ}
    (hf : ConvexIncreasingOn S f) (hg : ConvexIncreasingOn T g) (hMap : MapsTo f S T) :
    ConvexIncreasingOn S (g ∘ f) := by
  refine ⟨⟨hf.convex.1,?_⟩,fun _ hy _ hz h => hg.mono (hMap hy) (hMap hz) (hf.mono hy hz h),
    fun _ hy => hg.nonneg _ (hMap hy)⟩
  intro y hy z hz a b ha hb hab
  exact (hg.mono (hMap (hf.convex.1 hy hz ha hb hab))
    (hg.convex.1 (hMap hy) (hMap hz) ha hb hab)
    (hf.convex.2 hy hz ha hb hab)).trans (hg.convex.2 (hMap hy) (hMap hz) ha hb hab)

/-- The genuine order-three integrand divided by the cubic endpoint
factor is convex in the Schur argument. -/
theorem nullSchurThreeRead_normalized_convex {U V : ℝ} (hU : U∈Icc (0:ℝ) 1) (hV : V∈Ico (0:ℝ) 1) :
    ConvexOn ℝ schurDomain (fun y=>nullSchurThreeRead (1-y) U V/(1-y)^3) := by
  let q (y : ℝ) := 1-y
  let d (y : ℝ) := 1-y*V
  let z (y : ℝ) := (1-V)/d y
  let u (y : ℝ) := q y*(1-U)/d y
  let k (y : ℝ) := 1.16-0.52*u y
  have hV₁ : 0<1-V := sub_pos.mpr hV.2
  have hv : V∈Icc (0:ℝ) 1 := ⟨hV.1,hV.2.le⟩
  have hU₀ : 0≤1-U := sub_nonneg.mpr hU.2
  have hQ (y : ℝ) (hy : y∈schurDomain) : 0<q y := sub_pos.mpr hy.2
  have hd₁ (y : ℝ) (hy : y∈schurDomain) : 1-V≤d y := by
    unfold d
    linarith only [mul_le_of_le_one_left hV.1 hy.2.le]
  have hD (y : ℝ) (hy : y∈schurDomain) : 0<d y := hV₁.trans_le (hd₁ y hy)
  have hZ₁ (y : ℝ) (hy : y∈schurDomain) : z y∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hV₁.le (hD y hy).le,(div_le_one (hD y hy)).mpr (hd₁ y hy)⟩
  have hZ₀ (y : ℝ) (hy : y∈schurDomain) : 1-z y=q y*V/d y := by
    unfold z
    field_simp [(hD y hy).ne']
    unfold q d
    ring
  have hU₁ (y : ℝ) (hy : y∈schurDomain) : u y≤1 := by
    have hD' : q y≤d y := by unfold q d; linarith only [mul_le_of_le_one_right hy.1 hv.2]
    exact (div_le_one (hD y hy)).mpr
      ((mul_le_of_le_one_right (hQ y hy).le (sub_le_self _ hU.1)).trans hD')
  have hqi : ConvexIncreasingOn schurDomain (fun y => (q y)⁻¹) := by
    simpa only [q,mul_one] using reciprocal_increasing_convex (v:=1) (by norm_num)
  have hdi : ConvexIncreasingOn schurDomain (fun y => (d y)⁻¹) := reciprocal_increasing_convex hv
  have hz : ConvexIncreasingOn schurDomain z := by
    simpa only [z,div_eq_mul_inv] using hdi.scale hV₁.le
  have hkN (y : ℝ) (hy : y∈schurDomain) : 0≤k y := by unfold k; linarith only [hU₁ y hy]
  have hk : ConvexIncreasingOn schurDomain k := by
    by_cases hVz : V=0
    · have he : k=fun y => 1.16-0.52*((1-y)*(1-U)) := by
        funext y
        unfold k u q d
        simp [hVz]
      rw [he]
      refine ⟨⟨convex_Ico _ _,?_⟩,?_,fun y hy => by simpa only [he] using hkN y hy⟩
      · intro y _ z' _ a b _ _ hab
        have hb : b=1-a := by linarith only [hab]
        subst b
        simp only [smul_eq_mul]
        apply le_of_eq
        ring
      · intro y _ z' _ h
        have hx := mul_nonneg (sub_nonneg.mpr h) hU₀
        nlinarith only [hx]
    · let C := 0.52*(1-U)/V
      have hC : 0≤C := by unfold C; exact div_nonneg (mul_nonneg (by norm_num) hU₀) hv.1
      have he (y : ℝ) (hy : y∈schurDomain) : C*z y+(1.16-C)=k y := by
        have hh := hZ₀ y hy
        have hZ : z y=1-q y*V/d y := by linarith only [hh]
        unfold k u C
        rw [hZ]
        field_simp [hVz,(hD y hy).ne']
        ring
      refine ⟨((hz.scale hC).convex.add_const _).congr he,?_ ,hkN⟩
      intro y hy z' hz' h
      rw [← he y hy,← he z' hz']
      exact add_le_add (mul_le_mul_of_nonneg_left (hz.mono hy hz' h) hC) le_rfl
  have hA₁ := ((hdi.pow 3).mul (hqi.pow 3)).scale
    (show 0≤0.25*(1-V)^3 from mul_nonneg (by norm_num) (pow_nonneg hV₁.le 3))
  have hA₂ := (((hdi.pow 4).mul (hqi.pow 2)).mul hk).scale
    (show 0≤(1-U)*(1-V)^3 from mul_nonneg hU₀ (pow_nonneg hV₁.le 3))
  have hA₃ := (hdi.pow 6).scale
    (show 0≤0.11*(1-U)^3*(1-V)^3 from mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg hU₀ 3)) (pow_nonneg hV₁.le 3))
  have hB := (compose_convex_increasing hz shapeThree_increasing_convex hZ₁).scale
    (show 0≤V^3/(1-V)^3 from div_nonneg (pow_nonneg hv.1 3) (pow_nonneg hV₁.le 3))
  refine (((hA₁.convex.add hA₂.convex).add hA₃.convex).add hB.convex).congr ?_
  intro y hy
  simp only [Pi.add_apply,Function.comp_apply]
  have hd' : 1-(1-(1-y))*V=d y := by unfold d; ring
  simp only [nullSchurThreeRead,hd']
  change _ = ((z y)^3*nullSchurP₃ (u y)+(1-z y)^3*nullSchurP₃ (z y))/(q y)^3
  rw [hZ₀ y hy]
  unfold shapeThree nullSchurP₃ k u z
  field_simp [(hD y hy).ne',(hQ y hy).ne',hV₁.ne']
  ring

open Response.SAT

/-- The actual selected third-order response divided by the cubic factor
is convex throughout the open-ended Schur interval. -/
theorem nullSchurThreeResponse_normalized_convex :
    ConvexOn ℝ schurDomain (fun y=>nullSchurThreeResponse (1-y)/(1-y)^3) := by
  let F (y : ℝ) (a : Input) :=
    nullSchurThreeRead (1-y) (nullPriorValues a).1 (nullPriorValues a).2/(1-y)^3
  have hInt (y : ℝ) (hy : y∈schurDomain) : Integrable (F y) nullPriorArms :=
    (nullSchurThreeRead_integrable ⟨sub_nonneg.mpr hy.2.le,sub_le_self _ hy.1⟩).div_const _
  have hEq (y : ℝ) : nullSchurThreeResponse (1-y)/(1-y)^3=∫ a, F y a ∂nullPriorArms := by
    unfold F
    rw [integral_div]
    rfl
  refine ⟨convex_Ico _ _,?_⟩
  intro y hy z hz α β ha hb hab
  have hM := (convex_Ico (0:ℝ) 1) hy hz ha hb hab
  simp only [smul_eq_mul] at hM ⊢
  rw [hEq,hEq,hEq]
  have hY := (hInt y hy).const_mul α
  have hZ := (hInt z hz).const_mul β
  have hAdd := integral_add hY hZ
  simp only [integral_const_mul] at hAdd
  rw [← hAdd]
  apply integral_mono_ae (hInt _ hM) (hY.add hZ)
  filter_upwards [nullOrientation_ae] with p hp
  have h := nullSchurThreeRead_normalized_convex (report p.1 p.2).property
    (show (nullOrientation p).val∈Ico (0:ℝ) 1 from ⟨(nullOrientation p).property.1,hp⟩)
  exact h.2 hy hz ha hb hab

end Response.SATSign

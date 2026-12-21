module

public import SATNullSchurTwoEndpoint
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
@[expose] public section

/-! Convexity of the actual selected order-two response on the Schur interval. -/

noncomputable section
namespace Response.SATSign
open Set Filter MeasureTheory
open scoped Topology

private def P₂' (u : ℝ) : ℝ := -0.602+0.430*u

private def shape (r z : ℝ) : ℝ :=
  r*z^3*nullSchurP₂ (r*(1-z))+(1-z)*z^2*nullSchurP₂ z

private def shapeFirst (r z : ℝ) : ℝ :=
  r*(3*z^2*nullSchurP₂ (r*(1-z))-r*z^3*P₂' (r*(1-z)))+
    (2*z-3*z^2)*nullSchurP₂ z+(1-z)*z^2*P₂' z

private def shapeSecond (r z : ℝ) : ℝ :=
  r*(6*z*nullSchurP₂ (r*(1-z))-6*r*z^2*P₂' (r*(1-z))+0.430*r^2*z^3)+
    (2-6*z)*nullSchurP₂ z+2*(2*z-3*z^2)*P₂' z+0.430*(1-z)*z^2

private theorem shape_deriv (r z : ℝ) : deriv (shape r) z=shapeFirst r z := by
  unfold shape shapeFirst nullSchurP₂ P₂'
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow,
    deriv_const, deriv_id'', deriv_const_sub_id, deriv_const_mul_id]
  ring

private theorem shapeFirst_deriv (r z : ℝ) : deriv (shapeFirst r) z=shapeSecond r z := by
  unfold shapeFirst shapeSecond nullSchurP₂ P₂'
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow,
    deriv_const, deriv_id'', deriv_const_sub_id, deriv_const_mul_id]
  ring

private theorem P₂_lower {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 0.613≤nullSchurP₂ u := by
  unfold nullSchurP₂
  have h : 0≤0.387-0.215*u := by linarith only [hu.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) h]

private theorem shape_second_bound {r z : ℝ} (hr : 1≤r) (hz : z∈Icc (0:ℝ) 1)
    (hu : r*(1-z)∈Icc (0:ℝ) 1) : 0≤2*shapeFirst r z+z*shapeSecond r z := by
  let u := r*(1-z)
  have hr₀ : 0≤r := by linarith only [hr]
  have hz₀ := hz.1
  have hD : P₂' u≤0 := by unfold P₂'; linarith only [hu.2]
  have h₁ : 12*0.613*z^2≤12*z^2*nullSchurP₂ u := by
    have h := mul_le_mul_of_nonneg_left (P₂_lower hu) (show 0≤12*z^2 by positivity)
    linarith only [h]
  have h₂ : 0≤-8*r*z^3*P₂' u := by
    exact mul_nonneg (by positivity : 0≤8*r*z^3) (neg_nonneg.mpr hD) |>.trans_eq (by ring)
  have h₃ : 0≤0.430*r^2*z^4 := by positivity
  have h₄ : 12*0.613*z^2≤r*(12*z^2*nullSchurP₂ u-8*r*z^3*P₂' u+0.430*r^2*z^4) := by
    have hsum : 12*0.613*z^2≤12*z^2*nullSchurP₂ u-8*r*z^3*P₂' u+0.430*r^2*z^4 :=
      le_trans h₁ (by linarith only [h₂,h₃])
    exact (le_mul_of_one_le_left (by positivity) hr).trans (mul_le_mul_of_nonneg_left hsum hr₀)
  have hz4 : z^4≤z^3 := by
    rw [pow_succ z 3]
    exact mul_le_of_le_one_right (pow_nonneg hz.1 3) hz.2
  have hzPoly : 0≤6-11.868*z+9.89*z^2 := by
    nlinarith only [sq_nonneg (z-0.6)]
  have he : 2*shapeFirst r z+z*shapeSecond r z =
      r*(12*z^2*nullSchurP₂ u-8*r*z^3*P₂' u+0.430*r^2*z^4)+
        (6*z-19.224*z^2+16.34*z^3-6.45*z^4) := by
    unfold shapeFirst shapeSecond u nullSchurP₂ P₂'
    ring
  rw [he]
  nlinarith only [h₄,hz4,mul_nonneg hz.1 hzPoly]

private theorem convex_zero_V {U : ℝ} (hU : U∈Icc (0:ℝ) 1) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun y=>nullSchurTwoRead (1-y) U 0) := by
  let f (y : ℝ) := (1-U)*nullSchurP₂ ((1-y)*(1-U))
  have hEq (y : ℝ) : f y=nullSchurTwoRead (1-y) U 0 := by
    unfold f nullSchurTwoRead
    norm_num
  apply ConvexOn.congr _ (fun y _=>hEq y)
  refine ⟨convex_Icc _ _,?_⟩
  intro y _ z _ α β hα hβ hs
  have hb : β=1-α := by linarith only [hs]
  subst β
  simp only [smul_eq_mul]
  have hN : 0≤0.215*(1-U)^3*α*(1-α)*(y-z)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (sub_nonneg.mpr hU.2) 3)) hα) hβ) (sq_nonneg _)
  have he : α*f y+(1-α)*f z-f (α*y+(1-α)*z)=0.215*(1-U)^3*α*(1-α)*(y-z)^2 := by
    unfold f nullSchurP₂
    ring
  linarith only [he,hN]

/-- The order-two integrand is convex on the full Schur interval for each
admissible pair of oriented probabilities. -/
theorem nullSchurTwoRead_convex {U V : ℝ} (hU : U∈Icc (0:ℝ) 1) (hV : V∈Ico (0:ℝ) 1)
    (hUV : U+V≤1) : ConvexOn ℝ (Icc (0:ℝ) 1) (fun y=>nullSchurTwoRead (1-y) U V) := by
  by_cases hV₀ : V=0
  · subst V
    exact convex_zero_V hU
  have hv : 0<V := lt_of_le_of_ne hV.1 (Ne.symm hV₀)
  have hv₁ : 0<1-V := sub_pos.mpr hV.2
  let r := (1-U)/V
  let c := V/(1-V)
  let d (y : ℝ) := 1-y*V
  let z (y : ℝ) := (1-V)/d y
  let f (y : ℝ) := c*shape r (z y)
  let f' (y : ℝ) := c^2*(z y)^2*shapeFirst r (z y)
  let f'' (y : ℝ) := c^3*(z y)^3*(2*shapeFirst r (z y)+z y*shapeSecond r (z y))
  have hc : 0≤c := div_nonneg hv.le hv₁.le
  have hr : 1≤r := (le_div_iff₀ hv).mpr (by linarith only [hUV])
  have hd₁ (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : 1-V≤d y := by
    unfold d
    linarith only [mul_le_of_le_one_left hV.1 hy.2]
  have hd (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : 0<d y := hv₁.trans_le (hd₁ y hy)
  have hz (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : z y∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv₁.le (hd y hy).le,(div_le_one (hd y hy)).mpr (hd₁ y hy)⟩
  have hz₁ (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : 1-z y=(1-y)*V/d y := by
    unfold z
    field_simp [(hd y hy).ne']
    unfold d
    ring
  have huEq (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : r*(1-z y)=(1-y)*(1-U)/d y := by
    rw [hz₁ y hy]
    unfold r
    field_simp [hV₀]
  have hu (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : r*(1-z y)∈Icc (0:ℝ) 1 := by
    rw [huEq y hy]
    have hy₁ := sub_nonneg.mpr hy.2
    have hD : 1-y≤d y := by unfold d; linarith only [mul_le_of_le_one_right hy.1 hV.2.le]
    exact ⟨div_nonneg (mul_nonneg hy₁ (sub_nonneg.mpr hU.2)) (hd y hy).le,
      (div_le_one (hd y hy)).mpr ((mul_le_of_le_one_right hy₁ (sub_le_self _ hU.1)).trans hD)⟩
  have hEq (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : f y=nullSchurTwoRead (1-y) U V := by
    have hA : c*r*(z y)^3=(1-U)*(z y)^2/d y := by
      unfold c r z
      field_simp [hv₁.ne',hV₀,(hd y hy).ne']
    have hB : c*(1-z y)*(z y)^2=(1-y)*V^2*(1-V)/(d y)^3 := by
      rw [hz₁ y hy]
      unfold c z
      field_simp [hv₁.ne',(hd y hy).ne']
    calc
      f y = (c*r*(z y)^3)*nullSchurP₂ (r*(1-z y))+(c*(1-z y)*(z y)^2)*nullSchurP₂ (z y) := by
        unfold f shape
        ring
      _ = _ := by
        rw [hA,hB,huEq y hy]
        simp only [nullSchurTwoRead,show 1-(1-(1-y))*V=d y by unfold d; ring,z]
  have hzD (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : HasDerivAt z (c*(z y)^2) y := by
    have hdy : HasDerivAt d (-V) y := by
      have h := HasDerivAt.sub (hasDerivAt_const y (1:ℝ)) (HasDerivAt.mul_const (hasDerivAt_id y) V)
      rw [one_mul,zero_sub] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl)
    convert (hasDerivAt_const y (1-V)).fun_div hdy (hd y hy).ne' using 1
    unfold c z
    field_simp [hv₁.ne',(hd y hy).ne']
    ring
  have hS (y : ℝ) : HasDerivAt (shape r) (shapeFirst r y) y := by
    rw [← shape_deriv]
    exact (show DifferentiableAt ℝ (shape r) y by unfold shape nullSchurP₂; fun_prop).hasDerivAt
  have hS' (y : ℝ) : HasDerivAt (shapeFirst r) (shapeSecond r y) y := by
    rw [← shapeFirst_deriv]
    exact (show DifferentiableAt ℝ (shapeFirst r) y by unfold shapeFirst nullSchurP₂ P₂'; fun_prop).hasDerivAt
  have hF (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : HasDerivAt f (f' y) y := by
    convert ((hS (z y)).comp y (hzD y hy)).const_mul c using 1
    · rfl
    · unfold f'
      ring
  have hF' (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : HasDerivAt f' (f'' y) y := by
    convert (((hzD y hy).fun_pow 2).const_mul (c^2)).fun_mul ((hS' (z y)).comp y (hzD y hy)) using 1
    · rfl
    · unfold f''
      norm_num
      ring
  refine (convexOn_of_hasDerivWithinAt2_nonneg (f:=f) (f':=f') (f'':=f'') (convex_Icc _ _)
    (fun y hy => (hF y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hF y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (hF' y (interior_subset hy)).hasDerivWithinAt) ?_).congr hEq
  intro y hy
  have hy' := interior_subset hy
  exact mul_nonneg (mul_nonneg (pow_nonneg hc 3) (pow_nonneg (hz y hy').1 3))
    (shape_second_bound hr (hz y hy') (hu y hy'))

open Response.SAT

private theorem nullPriorValues_triangle (a : Input) :
    (nullPriorValues a).1+(nullPriorValues a).2≤1 := by
  let u := a.1.val
  let v := a.2.val
  have hs : W v u=W u v := by unfold W; ring
  have hW : 0≤W u v := (alive a.1 a.2).property.1
  change update u v+update v u≤1
  unfold update
  rw [hs,← add_div]
  by_cases h : W u v=0
  · simp [h]
  · apply (div_le_one (lt_of_le_of_ne hW (Ne.symm h))).mpr
    unfold W force
    nlinarith only [mul_nonneg a.1.property.1 a.2.property.1]

/-- Averaging the pointwise convex integrand under the selected scalar
law preserves convexity on the closed interval of Schur test arguments. -/
theorem nullSchurTwoResponse_convex :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun y=>nullSchurTwoResponse (1-y)) := by
  let F (y : ℝ) (p : Input) := nullSchurTwoRead (1-y) (nullPriorValues p).1 (nullPriorValues p).2
  have hI (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : Integrable (F y) nullPriorArms :=
    nullSchurTwoRead_integrable ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  have hv : ∀ᵐ p ∂nullPriorArms, (nullOrientation p).val<1 := by
    apply (ae_map_iff nullOrientation_meas.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp
    rw [nullOrientation_map]
    exact SATModel.Boundary.regular.1
  refine ⟨convex_Icc _ _,?_⟩
  intro y hy z hz a b ha hb hab
  have hM := (convex_Icc (0:ℝ) 1) hy hz ha hb hab
  simp only [smul_eq_mul] at hM ⊢
  change (∫ p, F (a*y+b*z) p ∂nullPriorArms)≤
    a*(∫ p, F y p ∂nullPriorArms)+b*(∫ p, F z p ∂nullPriorArms)
  have hY := (hI y hy).const_mul a
  have hZ := (hI z hz).const_mul b
  have hEq := integral_add hY hZ
  simp only [integral_const_mul] at hEq
  rw [← hEq]
  apply integral_mono_ae (hI _ hM) (hY.add hZ)
  filter_upwards [hv] with p hp
  have h := nullSchurTwoRead_convex (report p.1 p.2).property
    (show (nullOrientation p).val∈Ico (0:ℝ) 1 from ⟨(nullOrientation p).property.1,hp⟩)
    (nullPriorValues_triangle p)
  exact h.2 hy hz ha hb hab

private theorem convex_grid_bound {f : ℝ→ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f)
    {a : ℝ×ℝ} {bs : List (ℝ×ℝ)} (hO : nullGridOrdered a bs)
    (hS : ∀ k∈a::bs, k.1∈S) (hF : ∀ k∈a::bs, f k.1≤k.2)
    {y : ℝ} (hy : a.1≤y) (hReach : ∃ k∈a::bs, y≤k.1) :
    f y≤nullLinearGrid y a bs := by
  induction bs generalizing a with
  | nil =>
    obtain ⟨z,hz,hyz⟩ := hReach
    have hz' : z=a := List.mem_singleton.mp hz
    subst z
    rw [le_antisymm hyz hy, nullLinearGrid]
    exact hF a (by simp)
  | cons b bs ih =>
    change a.1<b.1 ∧ a.2≤b.2 ∧ nullGridOrdered b bs at hO
    by_cases hyb : y≤b.1
    · rw [nullLinearGrid, ite_eq_left hyb]
      let d := b.1-a.1
      let l := (b.1-y)/d
      let r := (y-a.1)/d
      have hd : 0<d := sub_pos.mpr hO.1
      have hd' : b.1-a.1≠0 := sub_ne_zero.mpr hO.1.ne'
      have hl : 0≤l := div_nonneg (sub_nonneg.mpr hyb) hd.le
      have hr : 0≤r := div_nonneg (sub_nonneg.mpr hy) hd.le
      have hsum : l+r=1 := by unfold l r d; field_simp [hd']; ring
      have hy' : l*a.1+r*b.1=y := by unfold l r d; field_simp [hd']; ring
      have h := hf.2 (hS a (by simp)) (hS b (by simp)) hl hr hsum
      simp only [smul_eq_mul,hy'] at h
      calc
        f y ≤ l*f a.1+r*f b.1 := h
        _ ≤ l*a.2+r*b.2 := add_le_add (mul_le_mul_of_nonneg_left (hF a (by simp)) hl)
          (mul_le_mul_of_nonneg_left (hF b (by simp)) hr)
        _ = nullChord a b y := by unfold nullChord l r d; field_simp [hd']; ring
    · rw [nullLinearGrid, ite_eq_right hyb]
      refine ih hO.2.2 (fun k hk=>hS k (List.mem_cons_of_mem _ hk))
        (fun k hk=>hF k (List.mem_cons_of_mem _ hk)) (le_of_not_ge hyb) ?_
      obtain ⟨z,hz,hyz⟩ := hReach
      rcases List.mem_cons.mp hz with he | ht
      · subst z
        exact (hyb (hyz.trans hO.1.le)).elim
      · exact ⟨z,ht,hyz⟩

/-- The actual Schur response is below the certified linear envelope as
soon as the proper knot inequalities are established. The endpoint
inequality at one follows directly from the selected inverse moment. -/
theorem nullSchurTwoResponse_le_envelope
    (hKnot : ∀ k∈firstSchurKnot::schurKnots, k.1<1 →
      nullSchurTwoResponse (1-(k.1:ℝ))≤(k.2:ℝ))
    {y : ℝ} (hy : y∈Icc (0:ℝ) 1) :
    nullSchurTwoResponse (1-y)≤nullSchurTwoEnvelope y := by
  have hO : nullGridOrdered firstSchurKnot schurKnots := by decide +kernel
  have hK : ∀ k∈firstSchurKnot::schurKnots, k.1∈Icc (0:ℚ) 1 ∧ (k.1=1 → k.2=5) := by
    decide +kernel
  have hEnd : (1,5)∈schurKnots := by decide +kernel
  unfold nullSchurTwoEnvelope
  refine convex_grid_bound nullSchurTwoResponse_convex (nullGridOrdered_cast hO) ?_ ?_ ?_ ?_
  · intro k hk
    change k∈(firstSchurKnot::schurKnots).map castNullKnot at hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    have h := (hK q hq).1
    change (q.1:ℝ)∈Icc (0:ℝ) 1
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · intro k hk
    change k∈(firstSchurKnot::schurKnots).map castNullKnot at hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    change nullSchurTwoResponse (1-(q.1:ℝ))≤(q.2:ℝ)
    by_cases h : q.1=1
    · rw [h,(hK q hq).2 h,Rat.cast_one,sub_self]
      have h₅ := nullSchurTwoResponse_le (q:=0) (by norm_num)
      simpa only [Rat.cast_ofNat] using h₅
    · exact hKnot q hq (lt_of_le_of_ne (hK q hq).1.2 h)
  · simpa only [castNullKnot,firstSchurKnot,Rat.cast_zero] using hy.1
  · refine ⟨castNullKnot (1,5),List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(1,5),hEnd,rfl⟩),?_⟩
    simpa only [castNullKnot,Rat.cast_one] using hy.2

/-- The actual order-two scalar test follows from the proper node
inequalities on the selected two-arm prior. -/
theorem nullSchurTwoResponse_scalar
    (hKnot : ∀ k∈firstSchurKnot::schurKnots, k.1<1 →
      nullSchurTwoResponse (1-(k.1:ℝ))≤(k.2:ℝ))
    {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    nullSchurTwoCostOf (fun y=>nullSchurTwoResponse (1-y)) p≤nullSchurTwoP p :=
  (nullSchurTwoCostOf_le (fun _ hy => nullSchurTwoResponse_le_envelope hKnot hy) hp).trans
    (nullSchurTwo_scalar hp)

end Response.SATSign

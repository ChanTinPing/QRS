module

public import Response.SATSign.FaceHighMesh
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

theorem sqrt_complement_concave :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun z=>Real.sqrt (1-z)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have h₁ : 0≤1-x := sub_nonneg.2 hx.2
  have h₂ : 0≤1-y := sub_nonneg.2 hy.2
  have hx' := Real.sq_sqrt h₁
  have hy' := Real.sq_sqrt h₂
  have hM : 0≤a*Real.sqrt (1-x)+b*Real.sqrt (1-y) := by positivity
  have hm : 1-(a*x+b*y)=a*(1-x)+b*(1-y) := by linarith
  have hs : (a*Real.sqrt (1-x)+b*Real.sqrt (1-y))^2≤1-(a*x+b*y) := by
    have he : a*(1-x)+b*(1-y)-(a*Real.sqrt (1-x)+b*Real.sqrt (1-y))^2 =
        a*b*(Real.sqrt (1-x)-Real.sqrt (1-y))^2 := by
      calc
        _ = a*(Real.sqrt (1-x))^2+b*(Real.sqrt (1-y))^2-
            (a*Real.sqrt (1-x)+b*Real.sqrt (1-y))^2 := by rw [hx',hy']
        _ = _ := by linear_combination -(a*(Real.sqrt (1-x))^2+b*(Real.sqrt (1-y))^2)*hab
    rw [hm]
    nlinarith only [he,show 0≤a*b*(Real.sqrt (1-x)-Real.sqrt (1-y))^2 by positivity]
  exact (Real.le_sqrt hM (hm ▸ add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂))).2 hs

noncomputable def highPressure (R z : ℝ) : ℝ := R/Real.sqrt (1-z)

noncomputable def highRaw {ι : Type*} (R z : ℝ) (g : ι→ℝ) (degree : ι→ℕ)
    (I : Finset ι) (p : ℝ) : ℝ :=
  highPressure R z*(Real.sqrt (1-p)-(1-p))+∑ i∈I,g i*p^(degree i+1)

theorem highPressure_point {ι : Type*} (I : Finset ι) (g : ι→ℝ) (degree : ι→ℕ)
    (R z : ℝ) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    highRaw R z g degree I p≤p*highMesh (highPressure R z) (fun i=>max (g i) 0) degree I
      (Real.sqrt (1-p)) := by
  let v := Real.sqrt (1-p)
  have hv : 0≤v := Real.sqrt_nonneg _
  have hv2 : v^2=1-p := Real.sq_sqrt (sub_nonneg.2 hp.2)
  have h₁ : v-(1-p)=p*(v/(1+v)) := by
    have hd : 1+v≠0 := by positivity
    field_simp [hd]
    nlinarith only [hv2]
  unfold highRaw highMesh
  change highPressure R z*(v-(1-p))+(∑ i∈I,g i*p^(degree i+1)) ≤
    p*(highPressure R z*(v/(1+v))+(∑ i∈I,max (g i) 0*(1-v^2)^degree i))
  rw [h₁,hv2,show 1-(1-p)=p by ring,mul_add,mul_sum]
  have hS : (∑ i∈I,g i*p^(degree i+1))≤∑ i∈I,p*(max (g i) 0*p^degree i) := by
    apply sum_le_sum
    intro i _
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right (le_max_left (g i) 0) (mul_nonneg (pow_nonneg hp.1 (degree i)) hp.1)
    nlinarith only [h]
  nlinarith only [hS]

theorem highPressure_conditional_first {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (I : Finset ι) (g : ι→ℝ) (degree : ι→ℕ)
    (R z : ℝ) (f : α→ℝ) (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1)
    (hf : Integrable f μ) (hm : (∫ i,f i ∂μ)=z)
    (hI : Integrable (fun i=>highRaw R z g degree I (f i)) μ)
    {T : ℝ}
    (hc : ∀ v∈Icc (0:ℝ) 1,highMesh (highPressure R z) (fun i=>max (g i) 0) degree I v≤T) :
    (∫ i,highRaw R z g degree I (f i) ∂μ)≤z*T := by
  have Rr := integral_mono_ae hI (hf.mul_const T) (by
    filter_upwards [hF] with i hi
    have hh := highPressure_point I g degree R z hi
    have hv : Real.sqrt (1-f i)∈Icc (0:ℝ) 1 :=
      ⟨Real.sqrt_nonneg _,(Real.sqrt_le_left (by norm_num)).2 (by linarith only [hi.1])⟩
    exact hh.trans (mul_le_mul_of_nonneg_left (hc _ hv) hi.1))
  rwa [integral_mul_const,hm] at Rr

theorem highPressure_conditional_second {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (I : Finset ι) (g : ι→ℝ) (degree : ι→ℕ)
    {R z : ℝ} (hR : 0≤R) (hz : z∈Icc (0:ℝ) 1) (hz' : z<1)
    (f : α→ℝ) (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1)
    (hf : Integrable f μ) (hfs : Integrable (fun i=>Real.sqrt (1-f i)) μ)
    (hm : (∫ i,f i ∂μ)=z)
    (hI : Integrable (fun i=>highRaw R z g degree I (f i)) μ) :
    (∫ i,highRaw R z g degree I (f i) ∂μ)≤
      z*(R/(1+Real.sqrt (1-z))+∑ i∈I,max (g i) 0) := by
  let G := ∑ i∈I,max (g i) 0
  let A := highPressure R z
  have hA : 0≤A := by unfold A highPressure; positivity
  have hC := sqrt_complement_concave.le_map_integral
    (by fun_prop : ContinuousOn (fun q:ℝ=>Real.sqrt (1-q)) (Icc 0 1)) isClosed_Icc hF hf hfs
  rw [hm] at hC
  have hRhs : Integrable (fun i=>A*(Real.sqrt (1-f i)-(1-f i))+f i*G) μ :=
    ((hfs.sub ((integrable_const _).sub hf)).const_mul A).add (hf.mul_const G)
  have hp : ∀ᵐ i ∂μ,highRaw R z g degree I (f i)≤A*(Real.sqrt (1-f i)-(1-f i))+f i*G := by
    filter_upwards [hF] with i hi
    unfold highRaw G
    rw [mul_sum]
    apply add_le_add le_rfl (sum_le_sum fun j _=>?_ )
    rw [pow_succ']
    have hL := mul_le_mul_of_nonneg_right (le_max_left (g j) 0) (mul_nonneg hi.1 (pow_nonneg hi.1 (degree j)))
    have hT := mul_le_of_le_one_right (mul_nonneg hi.1 (le_max_right (g j) 0)) (pow_le_one₀ hi.1 hi.2 (n:=degree j))
    nlinarith only [hL,hT]
  have Rr := integral_mono_ae hI hRhs hp
  have hI0 : Integrable (fun i=>1-f i) μ := (integrable_const _).sub hf
  have hI1 : Integrable (fun i=>A*(Real.sqrt (1-f i)-(1-f i))) μ := (hfs.sub hI0).const_mul A
  have hI2 : Integrable (fun i=>f i*G) μ := hf.mul_const G
  rw [integral_add hI1 hI2,
    integral_const_mul,integral_sub hfs hI0,
    integral_sub (integrable_const _) hf,integral_const,probReal_univ,one_smul,integral_mul_const,hm] at Rr
  refine Rr.trans ((add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hC _) hA) le_rfl).trans ?_)
  let w := Real.sqrt (1-z)
  have hw : 0<w := Real.sqrt_pos.2 (sub_pos.2 hz')
  have hsq : w^2=1-z := Real.sq_sqrt (sub_nonneg.2 hz.2)
  change (R/w)*(w-(1-z))+z*G≤z*(R/(1+w)+G)
  apply le_of_eq
  have hw' : 1+w≠0 := by positivity
  field_simp [hw.ne',hw']
  linear_combination R*hsq

end Response.SATSign

module

public import CriticalQueryActualLatePhysicalPerronNormalize
@[expose] public section

/-! Mean-one signed eigenmode is controlled by mean-square physical
degree deviation, not by a supremum estimate on the individual rows. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped InnerProductSpace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] [Nonempty V] in
theorem host_dot_cauchy (f g : V→ℝ) :
    |hostDot f g|≤euclid f*euclid g := by
  rw [←hostVector_norm,←hostVector_norm]
  have h := abs_real_inner_le_norm (hostVector f) (hostVector g)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change |∑ x,g x*f x|≤_ at h
  unfold hostDot
  simpa only [mul_comm] using h

omit [DecidableEq V] [Nonempty V] in
theorem host_mean_add (f g : V→ℝ) :
    hostMean (fun x=>f x+g x)=hostMean f+hostMean g := by
  unfold hostMean
  rw [sum_add_distrib,add_div]

omit [DecidableEq V] [Nonempty V] in
theorem host_mean_scale (a : ℝ) (f : V→ℝ) :
    hostMean (fun x=>a*f x)=a*hostMean f := by
  unfold hostMean
  rw [←mul_sum,mul_div_assoc]

omit [DecidableEq V] in
theorem host_mean_const (c : ℝ) : hostMean (fun _ : V=>c)=c := by
  have hN : 0<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  unfold hostMean
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

omit [DecidableEq V] [Nonempty V] in
theorem host_mean_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    hostMean (degreeReal G)=forestActualMeanDegree (univ : Finset V) G := by
  unfold hostMean forestActualMeanDegree forestUniformMean
  simp only [card_univ,degreeReal_eq_forest_univ_degree]

omit [DecidableEq V] [Nonempty V] in
theorem host_error_operator_add (G : SimpleGraph V) (f g : V→ℝ) (x : V) :
    nativeHostErrorOperator G (fun y=>f y+g y) x=
      nativeHostErrorOperator G f x+nativeHostErrorOperator G g x := by
  unfold nativeHostErrorOperator forestKernelApply
  simp only [mul_add,sum_add_distrib]

omit [DecidableEq V] in
theorem host_error_operator_constant_profile (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    nativeHostErrorOperator G (fun _=>1) x=
      degreeReal G x-forestActualMeanDegree univ G := by
  rw [native_host_error_subtract,host_mean_const,mul_one]
  simp [hostStep,degreeReal]

omit [DecidableEq V] in
theorem native_host_perron_deviation_of_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (Λ L : ℝ) (φ : V→ℝ)
    (hφ : hostMean φ=1) (hEq : ∀ v,hostStep G 1 φ v=Λ*φ v)
    (hΛ : forestActualMeanDegree univ G≤Λ)
    (hL : 0≤L) (hSpec : forestSpectralOpOK univ G (L^2)) (hSmall : L<forestActualMeanDegree univ G) :
    let d := forestActualMeanDegree (univ : Finset V) G
    let s := fun x=>degreeReal G x-d
    let e := fun x=>φ x-1
    euclid e≤euclid s/(Λ-L) ∧
      0≤Λ-d ∧
      Λ-d≤(euclid s)^2/((Fintype.card V:ℝ)*(Λ-L)) := by
  dsimp only
  let d := forestActualMeanDegree (univ : Finset V) G
  let S := fun x=>degreeReal G x-d
  let e := fun x=>φ x-1
  let A := nativeHostErrorOperator G
  let N := (Fintype.card V:ℝ)
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hΛ0 : 0<Λ := hL.trans_lt (hSmall.trans_le hΛ)
  have hη : 0<Λ-L := sub_pos.mpr (hSmall.trans_le hΛ)
  have HE (x : V) : A φ x=Λ*φ x-d := by
    unfold A
    rw [native_host_error_subtract,hEq,hφ,mul_one]
  have HE' (x : V) : A φ x=S x+A e x := by
    have h : φ=(fun y=>1+e y) := by funext y; unfold e; ring
    unfold A
    rw [congrFun (congrArg (nativeHostErrorOperator G) h) x,host_error_operator_add,host_error_operator_constant_profile]
  have hSM : hostMean S=0 := by
    change hostMean (fun x=>degreeReal G x+ -d)=0
    rw [host_mean_add,host_mean_degree,host_mean_const]
    exact add_neg_cancel d
  have hM₁ : hostMean (A φ)=Λ-d := by
    have hh : A φ=(fun x=>Λ*φ x+ -d) := by
      funext x
      rw [HE,sub_eq_add_neg]
    rw [hh,host_mean_add,host_mean_scale,hφ,mul_one,host_mean_const]
    rfl
  have hM₂ : hostMean (A φ)=hostMean (A e) := by
    have hh : A φ=(fun x=>S x+A e x) := funext HE'
    rw [hh,host_mean_add,hSM,zero_add]
  have heq : (fun x=>Λ*e x)=(fun x=>S x+hostCenter (A e) x) := by
    funext x
    have hh := hM₁.symm.trans hM₂
    change Λ*(φ x-1)=S x+(A e x-hostMean (A e))
    rw [←hh]
    linarith only [HE x,HE' x]
  have hEe := native_host_error_operator_norm G hL hSpec e
  have hSub : euclid e≤euclid S/(Λ-L) := by
    have hh := host_euclid_triangle S (hostCenter (A e))
    rw [←heq,host_euclid_scale,abs_of_pos hΛ0] at hh
    have hc := (native_host_center_norm (A e)).trans hEe
    apply (le_div_iff₀ hη).mpr
    linarith only [hh,hc]
  have hRows (x : V) : hostStep G 1 (fun _=>1) x=degreeReal G x := by simp [hostStep,degreeReal]
  have hSumφ : ∑ x,φ x=N := by
    unfold hostMean at hφ
    exact (div_eq_iff (ne_of_gt hN)).mp hφ |>.trans (one_mul N)
  have hSum (f : V→ℝ) : ∑ x,hostStep G 1 f x=∑ x,f x*degreeReal G x := by
    have he := hostStep_selfAdjoint G 1 f (fun _=>1)
    simpa only [hostDot,mul_one,hRows] using he
  have hDot : N*(Λ-d)=hostDot e S := by
    have ha : ∑ x,φ x*degreeReal G x=Λ*N := by
      rw [←hSum φ]
      simp only [hEq,←mul_sum,hSumφ]
    have hb : ∑ x,degreeReal G x=N*d := by
      have he := forest_actual_mean_degree_eq (univ : Finset V) G (by simpa only [card_univ] using hN)
      simpa only [card_univ,degreeReal_eq_forest_univ_degree] using he
    unfold hostDot
    have hC (x : V) : e x*S x=φ x*degreeReal G x-degreeReal G x-d*φ x+d := by
      unfold e S
      ring
    simp only [hC,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change N*(Λ-d)=(∑ x,φ x*degreeReal G x)-(∑ x,degreeReal G x)-d*(∑ x,φ x)+N*d
    rw [ha,hb,hSumφ]
    ring
  refine ⟨hSub,sub_nonneg.mpr hΛ,?_⟩
  have ht := (le_abs_self (hostDot e S)).trans (host_dot_cauchy e S)
  rw [←hDot] at ht
  have hf := ht.trans (mul_le_mul_of_nonneg_right hSub (Real.sqrt_nonneg _))
  apply (le_div_iff₀ (mul_pos hN hη)).mpr
  have hh := mul_le_mul_of_nonneg_right hf hη.le
  have hv : euclid S/(Λ-L)*euclid S*(Λ-L)=(euclid S)^2 := by field_simp; ring
  rw [hv] at hh
  linarith only [hh]

#print axioms native_host_perron_deviation_of_degree
end
end JSP960.CriticalQuery.FixedSample

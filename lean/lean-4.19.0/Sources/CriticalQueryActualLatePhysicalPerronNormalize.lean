module

public import CriticalQueryActualLatePhysicalPerron
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def hostVector (f : V→ℝ) : EuclideanSpace ℝ V := (WithLp.equiv 2 _).symm f

omit [DecidableEq V] [Nonempty V] in
theorem hostVector_norm (f : V→ℝ) : ‖hostVector f‖=euclid f := by
  rw [EuclideanSpace.norm_eq]
  simp only [hostVector,euclid,Real.norm_eq_abs,sq_abs]
  rfl

omit [DecidableEq V] [Nonempty V] in
theorem host_euclid_triangle (f g : V→ℝ) :
    euclid (fun x=>f x+g x)≤euclid f+euclid g := by
  rw [←hostVector_norm,←hostVector_norm,←hostVector_norm]
  exact norm_add_le _ _

omit [DecidableEq V] [Nonempty V] in
theorem host_euclid_scale (c : ℝ) (f : V→ℝ) :
    euclid (fun x=>c*f x)= |c| * euclid f := by
  rw [←hostVector_norm,←hostVector_norm]
  exact norm_smul c _

omit [DecidableEq V] [Nonempty V] in
theorem host_euclid_pos_of_ne_zero (f : V→ℝ) (hf : f≠0) : 0<euclid f := by
  rw [←hostVector_norm]
  apply norm_pos_iff.mpr
  intro he
  exact hf ((WithLp.equiv 2 _).symm.injective he)

def hostMean (f : V→ℝ) : ℝ := (∑ x,f x)/(Fintype.card V:ℝ)

def hostCenter (f : V→ℝ) (x : V) : ℝ := f x-hostMean f

def nativeHostErrorOperator (G : SimpleGraph V) (f : V→ℝ) (x : V) : ℝ :=
  forestKernelApply univ (fun x y=>forestAdjMatrix G x y-
    forestActualMeanDegree univ G/(Fintype.card V:ℝ)) f x

omit [DecidableEq V] [Nonempty V] in
theorem native_host_error_subtract (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ) (x : V) :
    nativeHostErrorOperator G f x=hostStep G 1 f x-forestActualMeanDegree univ G*hostMean f := by
  rw [←congrFun (native_host_point_matrix_mul G f) x]
  unfold nativeHostErrorOperator forestKernelApply hostMean Matrix.mulVec dotProduct
  simp only [sub_mul,sum_sub_distrib,←mul_sum]
  rw [div_mul_eq_mul_div,mul_div_assoc]

omit [DecidableEq V] [Nonempty V] in
theorem native_host_error_operator_norm (G : SimpleGraph V) {L : ℝ} (hL : 0≤L)
    (h : forestSpectralOpOK univ G (L^2)) (f : V→ℝ) :
    euclid (nativeHostErrorOperator G f)≤L*euclid f := by
  have hs (f : V→ℝ) : (euclid f)^2=∑ x,(f x)^2 := Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg _))).mp
  change (euclid (nativeHostErrorOperator G f))^2≤(L*euclid f)^2
  rw [mul_pow,hs,hs]
  exact h f

omit [DecidableEq V] in
theorem native_host_center_norm (f : V→ℝ) : euclid (hostCenter f)≤euclid f := by
  let N := (Fintype.card V:ℝ)
  let a := hostMean f
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hA : ∑ x,f x=N*a := by
    dsimp only [a,hostMean,N]
    field_simp
  have hs (g : V→ℝ) : (euclid g)^2=∑ x,(g x)^2 := Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  change (euclid (hostCenter f))^2≤(euclid f)^2
  rw [hs,hs]
  change ∑ x,(f x-a)^2≤_
  have he (x : V) : (f x-a)^2=(f x)^2-2*a*f x+a^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,hA]
  change (∑ x,f x^2)-2*a*(N*a)+N*a^2≤_
  have hn : 0≤N*a^2 := by positivity
  nlinarith only [hn]

theorem native_host_perron_normalized (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} (hL : 0≤L) (hSpec : forestSpectralOpOK univ G (L^2))
    (hSmall : L<forestActualMeanDegree univ G) :
    ∃ Λ : ℝ, ∃ φ : V→ℝ, hostMean φ=1 ∧ forestActualMeanDegree univ G≤Λ ∧
      ∀ v,hostStep G 1 φ v=Λ*φ v := by
  obtain ⟨Λ,f,hf,hΛ,hEq⟩ := native_host_adjacency_eigenvalue_at_least_mean G
  let d := forestActualMeanDegree univ G
  let a := hostMean f
  have hE (x : V) := native_host_error_subtract G f x
  have ha : a≠0 := by
    intro hz
    have he : nativeHostErrorOperator G f=(fun x=>Λ*f x) := by
      funext x
      rw [hE,hEq,show hostMean f=0 from hz,mul_zero,sub_zero]
    have hh := native_host_error_operator_norm G hL hSpec f
    rw [he,host_euclid_scale,abs_of_nonneg (show 0≤Λ from hL.trans (hSmall.le.trans hΛ))] at hh
    exact (not_le_of_gt (hSmall.trans_le hΛ))
      (le_of_mul_le_mul_right hh (host_euclid_pos_of_ne_zero f hf))
  let φ := fun x=>a⁻¹*f x
  refine ⟨Λ,φ,?_,hΛ,?_⟩
  · unfold φ hostMean
    rw [←mul_sum]
    change a⁻¹*(∑ x,f x)/(Fintype.card V:ℝ)=1
    rw [mul_div_assoc,show (∑ x,f x)/(Fintype.card V:ℝ)=a from rfl,inv_mul_cancel₀ ha]
  · intro x
    unfold φ hostStep
    simp only [one_mul,←mul_sum]
    have hx := hEq x
    unfold hostStep at hx
    rw [one_mul] at hx
    rw [hx]
    ring

#print axioms native_host_perron_normalized
end
end JSP960.CriticalQuery.FixedSample

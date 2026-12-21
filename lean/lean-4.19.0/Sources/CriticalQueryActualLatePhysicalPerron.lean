module

public import CriticalQueryActualLateNativeJointGate
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.LinearAlgebra.Matrix.Spectrum
@[expose] public section

/-! Literal adjacency Perron input; this is not the degree-stationary
random-walk operator used for the physical connector. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped InnerProductSpace Matrix
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem native_host_point_matrix_mul (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ) :
    (forestAdjMatrix G : Matrix V V ℝ) *ᵥ f=hostStep G 1 f := by
  classical
  funext x
  change ∑ y,forestAdjMatrix G x y*f y=(1:ℝ)*(∑ y∈neighbors G x,f y)
  unfold neighbors hostHits
  simp only [one_mul,sum_filter,mem_univ,true_and]
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [forestAdjMatrix,h]

omit [Fintype V] [DecidableEq V] in
theorem native_host_real_adjacency_isHermitian (G : SimpleGraph V) :
    Matrix.IsHermitian (forestAdjMatrix G : Matrix V V ℝ) := by
  ext x y
  change (starRingEnd ℝ) (forestAdjMatrix G y x)=forestAdjMatrix G x y
  rw [forest_adj_matrix_symm G y x]
  rfl

theorem native_host_adjacency_eigenvalue_at_least_mean [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ Λ : ℝ, ∃ f : V→ℝ,
      f≠0 ∧ forestActualMeanDegree (univ : Finset V) G≤Λ ∧
      ∀ v,hostStep G 1 f v=Λ*f v := by
  classical
  let A : Matrix V V ℝ := forestAdjMatrix G
  let L := Matrix.toEuclideanLin A
  have hL : L.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp (native_host_real_adjacency_isHermitian G)
  let T := hL.toSelfAdjoint
  let a : EuclideanSpace ℝ V := (WithLp.equiv 2 _).symm (fun _=>1)
  let rad := ‖a‖
  have ha : a≠0 := by
    intro he
    let v : V := Classical.choice inferInstance
    have hh := congrArg (fun f : EuclideanSpace ℝ V=>f v) he
    change (1:ℝ)=0 at hh
    norm_num at hh
  have hrad : 0<rad := norm_pos_iff.mpr ha
  have hS : IsCompact (Metric.sphere (0:EuclideanSpace ℝ V) rad) := isCompact_sphere _ _
  have haMem : a∈Metric.sphere (0:EuclideanSpace ℝ V) rad := by simp [rad]
  obtain ⟨x,hx,hMax⟩ := hS.exists_isMaxOn ⟨a,haMem⟩ T.val.reApplyInnerSelf_continuous.continuousOn
  have hxnorm : ‖x‖=rad := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
  have hx0 : x≠0 := norm_pos_iff.mp (hxnorm ▸ hrad)
  have hLocal : IsLocalExtrOn T.val.reApplyInnerSelf (Metric.sphere 0 ‖x‖) x :=
    Or.inr (by simpa only [←hxnorm] using hMax.localize)
  let Λ : ℝ := T.val.rayleighQuotient x
  have hEq := T.prop.eq_smul_self_of_isLocalExtrOn hLocal
  let f : V→ℝ := WithLp.equiv 2 _ x
  have hF : f≠0 := fun he=>hx0 ((WithLp.equiv 2 _).injective (by simpa only [f] using he))
  refine ⟨Λ,f,hF,?_,?_⟩
  · have hAt := hMax haMem
    have hN : 0<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
    have hq : ‖a‖^2=(Fintype.card V:ℝ) := by
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
      simp [a]
    have hOnce (v : V) : hostStep G 1 (fun _=>1) v=degreeReal G v := by
      simp [hostStep,degreeReal]
    have hCalc (v : V) : (T.val a) v=degreeReal G v := by
      change (Matrix.toEuclideanLin A a) v=_
      rw [Matrix.toEuclideanLin_apply]
      change (A *ᵥ (fun _=>1)) v=_
      rw [native_host_point_matrix_mul]
      exact hOnce v
    have hT : T.val.reApplyInnerSelf a=
        (Fintype.card V:ℝ)*forestActualMeanDegree (univ : Finset V) G := by
      unfold ContinuousLinearMap.reApplyInnerSelf
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [RCLike.re_to_real]
      have hN' : (0:ℝ)<((univ : Finset V).card:ℝ) := by rwa [card_univ]
      have hD := forest_actual_mean_degree_eq _ G hN'
      rw [card_univ] at hD
      simp only [degreeReal_eq_forest_univ_degree] at hD
      change ∑ v,(1:ℝ)*(T.val a) v=_
      simpa only [hCalc,one_mul] using hD
    change forestActualMeanDegree (univ : Finset V) G≤T.val.reApplyInnerSelf x/‖x‖^2
    rw [hxnorm,show rad^2=(Fintype.card V:ℝ) from hq]
    apply (le_div_iff₀ hN).mpr
    rw [mul_comm,←hT]
    exact hAt
  · intro v
    have hv := congrArg (fun y : EuclideanSpace ℝ V=>y v) hEq
    change (Matrix.toEuclideanLin A x) v=Λ*f v at hv
    rw [Matrix.toEuclideanLin_apply] at hv
    change (A *ᵥ f) v=Λ*f v at hv
    rw [native_host_point_matrix_mul] at hv
    exact hv

#print axioms native_host_adjacency_eigenvalue_at_least_mean
end
end JSP960.CriticalQuery.FixedSample

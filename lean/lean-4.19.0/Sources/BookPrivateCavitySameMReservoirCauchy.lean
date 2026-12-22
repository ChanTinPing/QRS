module

public import BookPrivateCavitySameMReservoirLogActivity
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Metric

theorem cauchy_first_on_closed_disc (f : ℂ→ℂ) (c : ℂ) (r M : ℝ) (hr : 0<r)
    (hDiff : ∀ z∈closedBall c r,DifferentiableAt ℂ f z)
    (hM : ∀ z∈closedBall c r, ‖f z‖≤M) :
    ‖deriv f c‖≤M/r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have hcl : closure (ball c r) ⊆ closedBall c r :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    exact (hDiff z (hcl hz)).differentiableWithinAt
  · exact fun z hz => hM z (sphere_subset_closedBall hz)

theorem cauchy_two_on_double_disc (f : ℂ→ℂ) (c : ℂ) (r M : ℝ) (hr : 0<r)
    (hDiff : ∀ z∈closedBall c (2*r),DifferentiableAt ℂ f z)
    (hDiff' : ∀ z∈closedBall c r,DifferentiableAt ℂ (deriv f) z)
    (hM : ∀ z∈closedBall c (2*r),‖f z‖≤M) :
    ‖deriv f c‖≤M/r ∧ ‖deriv (deriv f) c‖≤M/r^2 := by
  have hFirst (z : ℂ) (hz : z∈closedBall c r) : ‖deriv f z‖≤M/r := by
    have hsub : closedBall z r⊆closedBall c (2*r) := by
      intro w hw
      have h1 := mem_closedBall.mp hw
      have h2 := mem_closedBall.mp hz
      exact mem_closedBall.mpr ((dist_triangle w z c).trans (by linarith))
    exact cauchy_first_on_closed_disc f z r M hr (fun w hw => hDiff w (hsub hw))
      (fun w hw => hM w (hsub hw))
  refine ⟨hFirst c (mem_closedBall_self hr.le),?_⟩
  have h := cauchy_first_on_closed_disc (deriv f) c r (M/r) hr hDiff' hFirst
  rwa [div_div,←pow_two] at h

variable {E K : Type*} [DecidableEq E] [DecidableEq K]

noncomputable def logActivityError (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 : ℂ) (w : ℂ) : ℂ :=
  deriv (logActivityPartition L A C a0) w/logActivityPartition L A C a0 w-
       (L.card:ℂ)*(a0*Complex.exp w)/(1+a0*Complex.exp w)

omit [DecidableEq K] in
theorem differentiable_logActivityPartition (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 : ℂ) :
    Differentiable ℂ (logActivityPartition L A C a0) :=
  fun w => (logActivityDerivative_sum L A C a0 w).differentiableAt

omit [DecidableEq K] in
theorem logActivityError_open_differentiable (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 : ℂ) :
    let U := {w : ℂ | logActivityPartition L A C a0 w≠0 ∧ 1+a0*Complex.exp w≠0}
    IsOpen U ∧ DifferentiableOn ℂ (logActivityError L A C a0) U := by
  let U := {w : ℂ | logActivityPartition L A C a0 w≠0 ∧ 1+a0*Complex.exp w≠0}
  have hZ := differentiable_logActivityPartition L A C a0
  have hP : Differentiable ℂ (fun w=>1+a0*Complex.exp w) :=
    (differentiable_const (1:ℂ)).add ((differentiable_const a0).mul Complex.differentiable_exp)
  have hOpen : IsOpen U := IsOpen.inter (isOpen_ne_fun hZ.continuous continuous_const)
    (isOpen_ne_fun hP.continuous continuous_const)
  have hDeriv := hZ.differentiableOn.deriv isOpen_univ
  refine ⟨hOpen,?_⟩
  unfold logActivityError
  apply DifferentiableOn.sub
  · exact (hDeriv.mono (Set.subset_univ _)).div hZ.differentiableOn (fun w hw => hw.1)
  · refine DifferentiableOn.div ?_ hP.differentiableOn (fun w (hw : w ∈ U) => hw.2)
    exact (differentiable_const (L.card:ℂ)).differentiableOn.mul
      ((differentiable_const a0).differentiableOn.mul Complex.differentiable_exp.differentiableOn)

theorem logActivityError_cauchy (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 c : ℂ) (a r : ℝ) (ha : 0≤a) (hr : 0<r)
    (hA : Admissible Δ L A C) (hsmall : a*(1+(Δ:ℝ))≤1/16)
    (hF : ∀ v∈L,Compatible A C {v}) (hdisc : ∀ w∈closedBall c (2*r),‖a0*Complex.exp w‖≤a) :
    ‖deriv (logActivityError L A C a0) c‖≤8*(L.card:ℝ)*a^2*(Δ:ℝ)/r ∧
      ‖deriv (deriv (logActivityError L A C a0)) c‖≤8*(L.card:ℝ)*a^2*(Δ:ℝ)/r^2 := by
  let U := {w : ℂ | logActivityPartition L A C a0 w≠0 ∧ 1+a0*Complex.exp w≠0}
  have hU : closedBall c (2*r)⊆U := by
    intro w hw
    have hnorm := hdisc w hw
    refine ⟨(reservoir_complex_zero_free Δ L A C (fun _ => a0*Complex.exp w) a ha hA hsmall
      (fun _ => hnorm)).1,?_⟩
    have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
    intro he
    have h : a0*Complex.exp w=-1 := by linear_combination he
    rw [h,norm_neg,norm_one] at hnorm
    linarith
  obtain ⟨hOpen,hDiff⟩ := logActivityError_open_differentiable L A C a0
  have hDiff' := hDiff.deriv hOpen
  apply cauchy_two_on_double_disc _ c r _ hr
  · exact fun w hw => (hDiff w (hU hw)).differentiableAt (hOpen.mem_nhds (hU hw))
  · intro w hw
    have hw' := hU (closedBall_subset_closedBall (show r≤2*r by linarith) hw)
    exact (hDiff' w hw').differentiableAt (hOpen.mem_nhds hw')
  · exact fun w hw => logActivityDerivative_error Δ L A C a0 w a ha hA hsmall hF (hdisc w hw)

end JSP960.BookPrivateCavity.SameM.Reservoir

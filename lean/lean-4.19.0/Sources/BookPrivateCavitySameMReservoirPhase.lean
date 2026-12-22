module

public import BookPrivateCavitySameMReservoirTaylor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Set

noncomputable def logDerivative (Z : ℂ→ℂ) (w : ℂ) := deriv Z w/Z w

noncomputable def imaginaryPhase (Z : ℂ→ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ in (0:ℝ)..t, logDerivative Z (Complex.I*s)*Complex.I

theorem derivAlongImaginary (Z : ℂ→ℂ) (t : ℝ) (h : DifferentiableAt ℂ Z (Complex.I*t)) :
    HasDerivAt (fun s : ℝ => Z (Complex.I*s)) (deriv Z (Complex.I*t)*Complex.I) t := by
  have hid : HasDerivAt (fun s : ℝ => Complex.I*s) Complex.I t := by
    have hi := ((hasDerivAt_id (t:ℂ)).const_mul Complex.I).comp_ofReal (z:=t)
    simpa using hi
  exact h.hasDerivAt.comp t hid

theorem logDerivative_open_diff (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z) :
    DifferentiableOn ℂ (logDerivative Z) {w | Z w≠0} := by
  unfold logDerivative
  exact ((hZ.differentiableOn.deriv isOpen_univ).mono (subset_univ _)).div
    hZ.differentiableOn (fun w hw => hw)

theorem logDerivative_along_diff (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z)
    (hN : ∀ t : ℝ,Z (Complex.I*t)≠0) (t : ℝ) :
    DifferentiableAt ℂ (logDerivative Z) (Complex.I*t) ∧
      DifferentiableAt ℂ (deriv (logDerivative Z)) (Complex.I*t) := by
  have hO : IsOpen {w | Z w≠0} := isOpen_ne_fun hZ.continuous continuous_const
  have hd := logDerivative_open_diff Z hZ
  exact ⟨(hd _ (hN t)).differentiableAt (hO.mem_nhds (hN t)),
    (hd.deriv hO _ (hN t)).differentiableAt (hO.mem_nhds (hN t))⟩

theorem imaginaryPhase_derivative (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z)
    (hN : ∀ t : ℝ,Z (Complex.I*t)≠0) (t : ℝ) :
    HasDerivAt (imaginaryPhase Z) (logDerivative Z (Complex.I*t)*Complex.I) t := by
  let f : ℝ→ℂ := fun s => logDerivative Z (Complex.I*s)*Complex.I
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact ((derivAlongImaginary _ s (logDerivative_along_diff Z hZ hN s).1).continuousAt.mul continuousAt_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (ContinuousAt.stronglyMeasurableAtFilter (s:=Set.univ) isOpen_univ
      (fun x _ => hcont.continuousAt (x:=x)) t (Set.mem_univ t)) hcont.continuousAt

theorem imaginaryPhase_exact (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z)
    (hN : ∀ t : ℝ,Z (Complex.I*t)≠0) (t : ℝ) :
    Z (Complex.I*t)/Z 0=Complex.exp (imaginaryPhase Z t) := by
  let q (s : ℝ) := Z (Complex.I*s)/Complex.exp (imaginaryPhase Z s)
  have hq (s : ℝ) : HasDerivAt q 0 s := by
    have hnum := derivAlongImaginary Z s (hZ (Complex.I*s))
    have hP := imaginaryPhase_derivative Z hZ hN s
    have hDen := (Complex.hasDerivAt_exp (imaginaryPhase Z s)).comp s hP
    have h := hnum.div hDen (Complex.exp_ne_zero _)
    convert h using 1
    · rfl
    rw [Function.comp_apply]
    unfold logDerivative
    field_simp [hN s]
    ring
  have hv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hq x).differentiableAt) (C:=0)
    (fun x _ => by rw [(hq x).deriv,norm_zero]) (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_mul] at hv
  have he : q t=q 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
  have h0 : q 0=Z 0 := by simp [q,imaginaryPhase]
  rw [h0] at he
  change Z (Complex.I*t)/Complex.exp (imaginaryPhase Z t)=Z 0 at he
  have hn0 : Z 0≠0 := by simpa using hN 0
  have hh := (div_eq_iff (Complex.exp_ne_zero (imaginaryPhase Z t))).mp he
  apply (div_eq_iff hn0).mpr
  simpa only [mul_comm] using hh

theorem imaginaryPhase_taylor (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z)
    (hN : ∀ t : ℝ,Z (Complex.I*t)≠0) (s M : ℝ) (hs : 0≤s) (hM : 0≤M)
    (h : ∀ θ∈Icc 0 s,‖deriv (deriv (logDerivative Z)) (Complex.I*θ)‖≤M) :
    ‖imaginaryPhase Z s-(s:ℂ)*logDerivative Z 0*Complex.I+(s:ℂ)^2/2*deriv (logDerivative Z) 0‖≤M*s^3 := by
  let d1 (θ : ℝ) := logDerivative Z (Complex.I*θ)*Complex.I
  let d2 (θ : ℝ) := -deriv (logDerivative Z) (Complex.I*θ)
  let d3 (θ : ℝ) := -deriv (deriv (logDerivative Z)) (Complex.I*θ)*Complex.I
  have h1 (θ : ℝ) : HasDerivAt (imaginaryPhase Z) (d1 θ) θ := imaginaryPhase_derivative Z hZ hN θ
  have h2 (θ : ℝ) : HasDerivAt d1 (d2 θ) θ := by
    have hD := (derivAlongImaginary (logDerivative Z) θ (logDerivative_along_diff Z hZ hN θ).1).mul_const Complex.I
    simpa [d1,d2,mul_assoc,Complex.I_mul_I] using hD
  have h3 (θ : ℝ) : HasDerivAt d2 (d3 θ) θ := by
    have hD := (derivAlongImaginary (deriv (logDerivative Z)) θ (logDerivative_along_diff Z hZ hN θ).2).neg
    simpa [d2,d3] using! hD
  have hb (θ : ℝ) (hθ : θ∈Icc 0 s) : ‖d3 θ‖≤M := by
    simpa [d3,norm_mul,Complex.norm_I] using h θ hθ
  have ht := real_complex_taylor_two (imaginaryPhase Z) d1 d2 d3 s M hs hM
    (fun θ _ => h1 θ) (fun θ _ => h2 θ) (fun θ _ => h3 θ) hb
  have he : imaginaryPhase Z s-imaginaryPhase Z 0-(s:ℂ)*d1 0-(s:ℂ)^2/2*d2 0 =
      imaginaryPhase Z s-(s:ℂ)*logDerivative Z 0*Complex.I+(s:ℂ)^2/2*deriv (logDerivative Z) 0 := by
    simp [imaginaryPhase,d1,d2]
    ring
  rwa [he] at ht

end JSP960.BookPrivateCavity.SameM.Reservoir

module

public import BookJointSurvivalBootstrap
@[expose] public section

/-! Uniform numerical stability of the finite normalized cavity system. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators

structure PrivateIncidence (R T I : Type*) where
  faces : R → Finset T
  left : T → R
  right : T → R
  selfMark : T → I
  leftMark : T → I
  rightMark : T → I
  markLeft : I → R
  markRight : I → R
  markLeftChild : I → I
  markRightChild : I → I

noncomputable def PrivateIncidence.forcing {R T I : Type*} (C : PrivateIncidence R T I)
    (h : ℝ) (z : R → ℝ) (u : I → ℝ) (e : R) : ℝ :=
  (1 - ((C.faces e).card : ℝ)/h) -
  (∑ v ∈ C.faces e,
    (cavityFaceWeight (z (C.left v)) (z (C.right v)) (u (C.selfMark v))
      (u (C.leftMark v)) (u (C.rightMark v)) - (1+z (C.left v)+z (C.right v))))/h

theorem PrivateIncidence.forcing_bound {R T I : Type*} (C : PrivateIncidence R T I)
    (h : ℝ) (hh : 0 < h) (z : R → ℝ) (u : I → ℝ) (e : R)
    {r η δ B : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/4) (hη : 0 ≤ η)
    (hz : ∀ i, |z i| ≤ r) (hu : ∀ i, |u i| ≤ r) (hU : ∀ i, |u i| ≤ η)
    (hForce : |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hCount : ((C.faces e).card : ℝ)/h ≤ B) :
    |C.forcing h z u e| ≤ δ+B*(3*η+400*r^2) := by
  let w := fun v =>
    cavityFaceWeight (z (C.left v)) (z (C.right v)) (u (C.selfMark v))
      (u (C.leftMark v)) (u (C.rightMark v)) - (1+z (C.left v)+z (C.right v))
  have hw (v : T) : |w v| ≤ 3*η+400*r^2 := by
    let x := z (C.left v)
    let y := z (C.right v)
    let a := u (C.selfMark v)
    let b := u (C.leftMark v)
    let c := u (C.rightMark v)
    have hE := cavityFace_linear_error hr0 hr (hz (C.left v)) (hz (C.right v))
      (hu (C.selfMark v)) (hu (C.leftMark v)) (hu (C.rightMark v))
    have hsum : |a+b+c| ≤ 3*η := (abs_add_le _ _).trans (by
      linarith [abs_add_le a b,hU (C.selfMark v),hU (C.leftMark v),hU (C.rightMark v)])
    change |cavityFaceWeight x y a b c - (1+x+y)| ≤ _
    rw [show cavityFaceWeight x y a b c - (1+x+y) =
      (cavityFaceWeight x y a b c - (1+x+y+a+b+c))+(a+b+c) by ring]
    have hE' : |cavityFaceWeight x y a b c - (1+x+y+a+b+c)| ≤ 400*r^2 := hE
    exact (abs_add_le _ _).trans (by linarith)
  have hs : |(∑ v ∈ C.faces e, w v)| ≤ ((C.faces e).card : ℝ)*(3*η+400*r^2) := by
    calc
      _ ≤ (∑ v ∈ C.faces e, |w v|) := Finset.abs_sum_le_sum_abs ..
      _ ≤ (∑ _v ∈ C.faces e, (3*η+400*r^2)) := Finset.sum_le_sum (fun v _ => hw v)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  change |(1-((C.faces e).card : ℝ)/h)-(∑ v ∈ C.faces e, w v)/h| ≤ _
  calc
    _ ≤ |1-((C.faces e).card : ℝ)/h| + |(∑ v ∈ C.faces e, w v)/h| := abs_sub ..
    _ ≤ δ + ((C.faces e).card : ℝ)*(3*η+400*r^2)/h := by
      rw [abs_div,abs_of_pos hh]
      exact add_le_add hForce (div_le_div_of_nonneg_right hs hh.le)
    _ = δ + (((C.faces e).card : ℝ)/h)*(3*η+400*r^2) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hCount (by positivity)) _


section Stability
variable {R T I : Type*} [Fintype R] [Fintype I]

noncomputable def PrivateIncidence.inside {R T I : Type*} (C : PrivateIncidence R T I)
    (h : ℝ) (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ) (i : I) (s : ℝ) : ℝ :=
  cavityChildWeight (Z s (C.markLeft i)) (Z s (C.markRight i))
    (U s (C.markLeftChild i)) (U s (C.markRightChild i)) / h

/-- Close the actual continuation ball using the directed equation's
stronger I = O(S/h) estimate instead of its a priori radius. The
integral equations are inputs; no existence theorem is hidden here. -/
theorem private_cavity_stability (C : PrivateIncidence R T I)
    (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ) (E : ℝ → ResourceOp R)
    {h r δ B P S : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hZc : Continuous Z) (hUc : Continuous U)
    (hZ0 : Z 0 = 0) (hU0 : U 0 = 0)
    (hE : ∀ s ∈ Icc 0 S, ‖E s‖ ≤ P)
    (hCount : ∀ e, ((C.faces e).card : ℝ)/h ≤ B)
    (hForce : ∀ e, |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hZ : ∀ t ∈ Icc 0 S, Z t =
      ∫ s in (0 : ℝ)..t, E (t-s) (C.forcing h (Z s) (U s)))
    (hU : ∀ t ∈ Icc 0 S, ∀ i,
      U t i = ∫ s in (0 : ℝ)..t, C.inside h Z U i s)
    (hUi : ∀ t ∈ Icc 0 S, ∀ i, IntervalIntegrable (C.inside h Z U i) volume 0 t)
    (hZi : ∀ t ∈ Icc 0 S, IntervalIntegrable
      (fun s => E (t-s) (C.forcing h (Z s) (U s))) volume 0 t)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h < r) :
    ∀ t ∈ Icc 0 S, ‖Z t‖+‖U t‖ ≤ P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h := by
  let η := 8*S/h
  let Q := δ+B*(3*η+400*r^2)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  apply continuous_first_exit_bound (hZc.norm.add hUc.norm)
  · simpa [hZ0,hU0] using hr0
  · exact hSmall
  intro t ht hShell
  have hZabs (s : ℝ) (hs : s ∈ Icc 0 t) (e : R) : |Z s e| ≤ r := by
    have h := norm_le_pi_norm (Z s) e
    rw [Real.norm_eq_abs] at h
    have hBnd := hShell s hs
    change ‖Z s‖ + ‖U s‖ ≤ r at hBnd
    linarith [hBnd,norm_nonneg (U s)]
  have hUabs (s : ℝ) (hs : s ∈ Icc 0 t) (i : I) : |U s i| ≤ r := by
    have h := norm_le_pi_norm (U s) i
    rw [Real.norm_eq_abs] at h
    have hBnd := hShell s hs
    change ‖Z s‖ + ‖U s‖ ≤ r at hBnd
    linarith [hBnd,norm_nonneg (Z s)]
  have hUbound (s : ℝ) (hs : s ∈ Icc 0 t) (i : I) :
      0 ≤ U s i ∧ U s i ≤ η := by
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    have hi := directed_incidence_on_small_ball hh hs.1 hr (fun v hv => by
      have hv' : v ∈ Icc 0 t := ⟨hv.1,hv.2.trans hs.2⟩
      exact ⟨hZabs v hv' (C.markLeft i),hZabs v hv' (C.markRight i),
        hUabs v hv' (C.markLeftChild i),hUabs v hv' (C.markRightChild i)⟩) (hUi s hs' i)
    rw [hU s hs' i]
    exact ⟨hi.1,hi.2.trans (div_le_div_of_nonneg_right (by linarith [hs'.2]) hh.le)⟩
  have hUmax : ‖U t‖ ≤ η := by
    apply (pi_norm_le_iff_of_nonneg hη).2
    intro i
    have h := hUbound t ⟨ht.1,le_rfl⟩ i
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hFmax (s : ℝ) (hs : s ∈ Icc 0 t) : ‖C.forcing h (Z s) (U s)‖ ≤ Q := by
    apply (pi_norm_le_iff_of_nonneg hQ).2
    intro e
    rw [Real.norm_eq_abs]
    exact C.forcing_bound h hh (Z s) (U s) e hr0.le hr hη (hZabs s hs) (hUabs s hs)
      (fun i => by
        have hi := hUbound s hs i
        simpa [abs_of_nonneg hi.1] using hi.2)
      (hForce e) (hCount e)
  let F := fun s => E (t-s) (C.forcing h (Z s) (U s))
  have hFn (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ P*Q := by
    have hm : t-s ∈ Icc 0 S := ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans ht.2⟩
    exact ((E (t-s)).le_opNorm _).trans
      (mul_le_mul (hE _ hm) (hFmax s hs) (norm_nonneg _) hP)
  have hZmax : ‖Z t‖ ≤ P*S*Q := by
    rw [hZ t ht]
    change ‖∫ s in (0 : ℝ)..t, F s‖ ≤ _
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _s in (0 : ℝ)..t, (P*Q) :=
        intervalIntegral.integral_mono_on ht.1 (hZi t ht).norm intervalIntegrable_const hFn
      _ = P*t*Q := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hP) hQ
  exact add_le_add hZmax hUmax

end Stability

end JSP960.BookJointSurvival


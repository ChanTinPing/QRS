module

public import BookJointSurvivalCavityForcing
public import BookPrivateCavitySameMStaticTrueDegreeGateSourceBounds
@[expose] public section

namespace JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {R T I : Type*} [Fintype R] [Fintype I]

/-- The same first-exit argument remains valid for a genuine smooth
one-type gate: regular child probabilities are attenuated by factors
in [0,1], and the row source gains a uniformly bounded perturbation. -/
theorem private_gated_cavity_stability (C : PrivateIncidence R T I)
    (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ) (E : ℝ → ResourceOp R)
    (J : ℝ→R→ℝ) (w : I→ℝ)
    {h r δ B P S K : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hZc : Continuous Z) (hUc : Continuous U)
    (hK : 0≤K) (hJ : ∀ s∈Icc 0 S,‖Z s‖+‖U s‖≤r→‖J s‖≤K) (hw : ∀ i,w i∈Icc 0 1)
    (hZ0 : Z 0 = 0) (hU0 : U 0 = 0)
    (hE : ∀ s ∈ Icc 0 S, ‖E s‖ ≤ P)
    (hCount : ∀ e, ((C.faces e).card : ℝ)/h ≤ B)
    (hForce : ∀ e, |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hZ : ∀ t ∈ Icc 0 S, Z t =
      ∫ s in (0 : ℝ)..t, E (t-s) (C.forcing h (Z s) (U s)+J s))
    (hU : ∀ t ∈ Icc 0 S, ∀ i,
      U t i = ∫ s in (0 : ℝ)..t, w i*C.inside h Z U i s)
    (hUi : ∀ t ∈ Icc 0 S, ∀ i, IntervalIntegrable (fun s=>w i*C.inside h Z U i s) volume 0 t)
    (hZi : ∀ t ∈ Icc 0 S, IntervalIntegrable
      (fun s => E (t-s) (C.forcing h (Z s) (U s)+J s)) volume 0 t)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)+K) + 8*S/h < r) :
    ∀ t ∈ Icc 0 S, ‖Z t‖+‖U t‖ ≤ P*S*(δ+B*(3*(8*S/h)+400*r^2)+K) + 8*S/h := by
  let η := 8*S/h
  let Q := δ+B*(3*η+400*r^2)+K
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  apply continuous_first_exit_bound (hZc.norm.add hUc.norm)
  · simpa [hZ0,hU0] using hr0
  · exact hSmall
  intro t ht hShell
  simp only [Pi.add_apply] at hShell
  have hZabs (s : ℝ) (hs : s ∈ Icc 0 t) (e : R) : |Z s e| ≤ r := by
    have h := norm_le_pi_norm (Z s) e
    rw [Real.norm_eq_abs] at h
    linarith [hShell s hs,norm_nonneg (U s)]
  have hUabs (s : ℝ) (hs : s ∈ Icc 0 t) (i : I) : |U s i| ≤ r := by
    have h := norm_le_pi_norm (U s) i
    rw [Real.norm_eq_abs] at h
    linarith [hShell s hs,norm_nonneg (Z s)]
  have hUbound (s : ℝ) (hs : s ∈ Icc 0 t) (i : I) :
      0 ≤ U s i ∧ U s i ≤ η := by
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    rw [hU s hs']
    have hPoint (v : ℝ) (hv : v∈Icc 0 s) :
        0≤w i*C.inside h Z U i v ∧ w i*C.inside h Z U i v≤8/h := by
      have hv' : v∈Icc 0 t := ⟨hv.1,hv.2.trans hs.2⟩
      have H := cavityChild_weight_bounded hr
        (hZabs v hv' (C.markLeft i)) (hZabs v hv' (C.markRight i))
        (hUabs v hv' (C.markLeftChild i)) (hUabs v hv' (C.markRightChild i))
      dsimp [PrivateIncidence.inside]
      exact ⟨mul_nonneg (hw i).1 (div_nonneg H.1 hh.le),
        (mul_le_of_le_one_left (div_nonneg H.1 hh.le) (hw i).2).trans
          (div_le_div_of_nonneg_right H.2 hh.le)⟩
    refine ⟨intervalIntegral.integral_nonneg hs.1 (fun v hv=>(hPoint v hv).1),?_⟩
    have H := intervalIntegral.integral_mono_on hs.1 (hUi s hs' i) intervalIntegrable_const
      (fun v hv=>(hPoint v hv).2)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    refine H.trans ?_
    dsimp [η]
    calc
      _ = 8*s/h := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hs'.2]) hh.le
  have hUmax : ‖U t‖ ≤ η := by
    apply (pi_norm_le_iff_of_nonneg hη).2
    intro i
    have h := hUbound t ⟨ht.1,le_rfl⟩ i
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hFbase (s : ℝ) (hs : s∈Icc 0 t) : ‖C.forcing h (Z s) (U s)‖≤δ+B*(3*η+400*r^2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro e
    rw [Real.norm_eq_abs]
    exact C.forcing_bound h hh (Z s) (U s) e hr0.le hr hη (hZabs s hs) (hUabs s hs)
      (fun i => by
        have hi := hUbound s hs i
        simpa [abs_of_nonneg hi.1] using hi.2)
      (hForce e) (hCount e)
  have hFmax (s : ℝ) (hs : s∈Icc 0 t) : ‖C.forcing h (Z s) (U s)+J s‖≤Q :=
    (norm_add_le _ _).trans (add_le_add (hFbase s hs) (hJ s ⟨hs.1,hs.2.trans ht.2⟩ (hShell s hs)))
  let F := fun s => E (t-s) (C.forcing h (Z s) (U s)+J s)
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

end
end JSP960.BookJointSurvival

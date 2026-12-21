module

public import BookJointSurvivalCavityODE
@[expose] public section

namespace JSP960.BookJointSurvival
open MeasureTheory Set NormedSpace
open scoped BigOperators

/-- Continuous endpoint values suffice for variation of constants; the derivative need hold only in the interior. -/
theorem vector_duhamel_identity_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (a : V →L[ℝ] V) (z F : ℝ → V) (t : ℝ)
    (ht : 0 ≤ t) (hC : ContinuousOn z (Icc 0 t))
    (hZ : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt z (a (z s)+F s) s)
    (hF : IntervalIntegrable (fun s => (exp ((t-s) • a)) (F s)) volume 0 t) :
    z t = (exp (t • a)) (z 0) +
      ∫ s in (0 : ℝ)..t, (exp ((t-s) • a)) (F s) := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  let G := fun s => (exp ((t-s) • a)) (z s)
  have hD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
      HasDerivAt G ((exp ((t-s) • a)) (F s)) s := by
    have hLin : HasDerivAt (fun x : ℝ => t-x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hL := (hasDerivAt_exp_smul_const a (t-s)).scomp s hLin
    convert hL.clm_apply (hZ s hs) using 1
    · rfl
    · change (exp ((t-s) • a)) (F s) =
        ((-1:ℝ) • (exp ((t-s) • a)*a)) (z s) +
        (exp ((t-s) • a)) (a (z s)+F s)
      simp only [neg_one_smul, neg_apply, ContinuousLinearMap.map_add]
      change (exp ((t-s) • a)) (F s) =
        -(exp ((t-s) • a)) (a (z s)) + ((exp ((t-s) • a)) (a (z s)) + (exp ((t-s) • a)) (F s))
      abel





  have hE : Continuous (fun s : ℝ => exp ((t-s) • a)) :=
    exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hE.continuousOn.clm_apply hC) hD hF
  have hEnds : G t - G 0 = z t - (exp (t • a)) (z 0) := by
    simp [G,exp_zero,one_apply_eq_self]
  rw [hEnds] at he
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)


variable {R T I : Type*} [Fintype R] [Fintype I]

/-- Closing the vector small ball directly from the differential
equations (in the normalized s time) and their supplied integrability. -/
theorem private_cavity_stability_of_interior_derivatives (C : PrivateIncidence R T I)
    (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ)
    {h r δ B P S : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hZc : Continuous Z) (hUc : Continuous U) (hZ0 : Z 0 = 0) (hU0 : U 0 = 0)
    (hE : ∀ s ∈ Icc 0 S, ‖exp ((-s) • C.transition h)‖ ≤ P)
    (hCount : ∀ e, ((C.faces e).card : ℝ)/h ≤ B)
    (hForce : ∀ e, |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hZ : ∀ s ∈ Ioo 0 S, HasDerivAt Z
      (fun e => 1-(∑ v ∈ C.faces e, cavityFaceWeight (Z s (C.left v))
         (Z s (C.right v)) (U s (C.selfMark v)) (U s (C.leftMark v))
           (U s (C.rightMark v)))/h) s)
    (hU : ∀ t ∈ Ioo 0 S, ∀ i, HasDerivAt (fun s => U s i) (C.inside h Z U i t) t)
    (hUi : ∀ t ∈ Icc 0 S, ∀ i, IntervalIntegrable (C.inside h Z U i) volume 0 t)
    (hZi : ∀ t ∈ Icc 0 S, IntervalIntegrable
      (fun s => (exp ((-(t-s)) • C.transition h)) (C.forcing h (Z s) (U s))) volume 0 t)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h < r) :
    ∀ t ∈ Icc 0 S, ‖Z t‖+‖U t‖ ≤ P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h := by
  let E := fun s : ℝ => exp ((-s) • C.transition h)
  apply private_cavity_stability C Z U E hh hr0 hr hδ hB hP hS hZc hUc hZ0 hU0
    hE hCount hForce _ _ hUi hZi hSmall
  · intro t ht
    have hZ' (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
        HasDerivAt Z ((-C.transition h) (Z s)+C.forcing h (Z s) (U s)) s := by
      have he := hZ s ⟨hs.1,hs.2.trans_le ht.2⟩
      convert he using 1
      ext e
      rw [Pi.add_apply,neg_apply,Pi.neg_apply,C.cavity_z_decomposition]
    have hZi' : IntervalIntegrable (fun s =>
        (exp ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s))) volume 0 t := by
      simpa only [smul_neg,← neg_smul] using hZi t ht
    have he := vector_duhamel_identity_interior (-C.transition h) Z
       (fun s => C.forcing h (Z s) (U s)) t ht.1 hZc.continuousOn hZ' hZi'
    calc
      _ = (exp (t • (-C.transition h))) (Z 0) +
        ∫ s in (0 : ℝ)..t,
          (exp ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s)) := he
      _ = _ := by rw [hZ0,map_zero,zero_add]; simp only [E,smul_neg,← neg_smul]
  · intro t ht i
    have hD : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt (fun s => U s i) (C.inside h Z U i s) s := by
      intro s hs
      exact hU s ⟨hs.1,hs.2.trans_le ht.2⟩ i
    have hCont : ContinuousOn (fun s => U s i) (Icc 0 t) :=
      ((continuous_apply i).comp hUc).continuousOn
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hCont hD (hUi t ht i)
    rw [hU0,Pi.zero_apply,sub_zero] at he
    exact he.symm


end JSP960.BookJointSurvival


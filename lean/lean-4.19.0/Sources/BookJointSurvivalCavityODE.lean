module

public import BookJointSurvivalCavityForcing
@[expose] public section

/-!
The normalized z,I equations supply their integral form directly.
-/

namespace JSP960.BookJointSurvival
open MeasureTheory Set NormedSpace
open scoped BigOperators

/-- Variation of constants for a bounded linear operator on a real
Banach space, with the actuator on the correct side of the semigroup. -/
theorem vector_duhamel_identity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (a : V →L[ℝ] V) (z F : ℝ → V) (t : ℝ)
    (hZ : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt z (a (z s)+F s) s)
    (hF : IntervalIntegrable (fun s => (exp ((t-s) • a)) (F s)) volume 0 t) :
    z t = (exp (t • a)) (z 0) +
      ∫ s in (0 : ℝ)..t, (exp ((t-s) • a)) (F s) := by
  let G := fun s => (exp ((t-s) • a)) (z s)
  have hD (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) :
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
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hF
  have hEnds : G t - G 0 = z t - (exp (t • a)) (z 0) := by
    simp [G,exp_zero,one_apply_eq_self]
  rw [hEnds] at he
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

variable {R T I : Type*} [Fintype R] [Fintype I]

noncomputable def PrivateIncidence.transition (C : PrivateIncidence R T I) (h : ℝ) : ResourceOp R :=
  ContinuousLinearMap.pi (fun e =>
    h⁻¹ • ∑ v ∈ C.faces e, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ℝ) (C.left v)+
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ℝ) (C.right v)))

omit [Fintype I] in
theorem PrivateIncidence.transition_apply (C : PrivateIncidence R T I) (h : ℝ)
    (z : R → ℝ) (e : R) :
    C.transition h z e = (∑ v ∈ C.faces e, (z (C.left v)+z (C.right v)))/h := by
  simp only [PrivateIncidence.transition,ContinuousLinearMap.pi_apply,smul_apply,
    sum_apply,add_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  ring

omit [Fintype I] in
/-- Exact decomposition: remove only the first derivatives with respect
to z, not the off-diagonal I terms. -/
theorem PrivateIncidence.cavity_z_decomposition (C : PrivateIncidence R T I) (h : ℝ)
    (z : R → ℝ) (u : I → ℝ) (e : R) :
    1-(∑ v ∈ C.faces e,
      cavityFaceWeight (z (C.left v)) (z (C.right v)) (u (C.selfMark v))
        (u (C.leftMark v)) (u (C.rightMark v)))/h =
    -(C.transition h z e)+C.forcing h z u e := by
  rw [C.transition_apply]
  unfold PrivateIncidence.forcing
  rw [Finset.sum_sub_distrib,show (∑ v ∈ C.faces e, (1+z (C.left v)+z (C.right v))) =
    ((C.faces e).card : ℝ)+(∑ v ∈ C.faces e, (z (C.left v)+z (C.right v))) by
      simp only [add_assoc,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]]
  ring

/-- Closing the vector small ball directly from the differential
equations (in the normalized s time) and their supplied integrability. -/
theorem private_cavity_stability_of_derivatives (C : PrivateIncidence R T I)
    (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ)
    {h r δ B P S : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hZc : Continuous Z) (hUc : Continuous U) (hZ0 : Z 0 = 0) (hU0 : U 0 = 0)
    (hE : ∀ s ∈ Icc 0 S, ‖exp ((-s) • C.transition h)‖ ≤ P)
    (hCount : ∀ e, ((C.faces e).card : ℝ)/h ≤ B)
    (hForce : ∀ e, |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hZ : ∀ s ∈ Icc 0 S, HasDerivAt Z
      (fun e => 1-(∑ v ∈ C.faces e, cavityFaceWeight (Z s (C.left v))
         (Z s (C.right v)) (U s (C.selfMark v)) (U s (C.leftMark v))
           (U s (C.rightMark v)))/h) s)
    (hU : ∀ t ∈ Icc 0 S, ∀ i, HasDerivAt (fun s => U s i) (C.inside h Z U i t) t)
    (hUi : ∀ t ∈ Icc 0 S, ∀ i, IntervalIntegrable (C.inside h Z U i) volume 0 t)
    (hZi : ∀ t ∈ Icc 0 S, IntervalIntegrable
      (fun s => (exp ((-(t-s)) • C.transition h)) (C.forcing h (Z s) (U s))) volume 0 t)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h < r) :
    ∀ t ∈ Icc 0 S, ‖Z t‖+‖U t‖ ≤ P*S*(δ+B*(3*(8*S/h)+400*r^2)) + 8*S/h := by
  let E := fun s : ℝ => exp ((-s) • C.transition h)
  apply private_cavity_stability C Z U E hh hr0 hr hδ hB hP hS hZc hUc hZ0 hU0
    hE hCount hForce _ _ hUi hZi hSmall
  · intro t ht
    have hZ' (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) :
        HasDerivAt Z ((-C.transition h) (Z s)+C.forcing h (Z s) (U s)) s := by
      rw [uIcc_of_le ht.1] at hs
      have he := hZ s ⟨hs.1,hs.2.trans ht.2⟩
      convert he using 1
      ext e
      rw [Pi.add_apply,neg_apply,Pi.neg_apply,C.cavity_z_decomposition]
    have hZi' : IntervalIntegrable (fun s =>
        (exp ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s))) volume 0 t := by
      simpa only [smul_neg,← neg_smul] using hZi t ht
    have he := vector_duhamel_identity (-C.transition h) Z
       (fun s => C.forcing h (Z s) (U s)) t hZ' hZi'
    calc
      _ = (exp (t • (-C.transition h))) (Z 0) +
        ∫ s in (0 : ℝ)..t,
          (exp ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s)) := he
      _ = _ := by rw [hZ0,map_zero,zero_add]; simp only [E,smul_neg,← neg_smul]
  · intro t ht i
    have hD : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => U s i) (C.inside h Z U i s) s := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hU s ⟨hs.1,hs.2.trans ht.2⟩ i
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hUi t ht i)
    rw [hU0,Pi.zero_apply,sub_zero] at he
    exact he.symm

end JSP960.BookJointSurvival


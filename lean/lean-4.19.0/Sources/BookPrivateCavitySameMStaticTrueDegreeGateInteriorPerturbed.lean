module

public import BookJointSurvivalCavityInterior
public import BookPrivateCavitySameMStaticTrueDegreeGateStability
@[expose] public section

namespace JSP960.BookJointSurvival
open MeasureTheory Set NormedSpace
open scoped BigOperators
noncomputable section
variable {R T I : Type*} [Fintype R] [Fintype I]

/-- Duhamel plus the first-exit bound on the actual one-type gated
progression, requiring the perturbation bound only in the prior ball. -/
theorem private_gated_cavity_stability_from_interior (C : PrivateIncidence R T I)
    (Z : ℝ → R → ℝ) (U : ℝ → I → ℝ) (J : ℝ→R→ℝ) (w : I→ℝ)
    {h r δ B P S K : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hK : 0≤K) (hJ : ∀ s∈Icc 0 S,‖Z s‖+‖U s‖≤r → ‖J s‖≤K)
    (hw : ∀ i,w i∈Icc 0 1) (hZc : Continuous Z) (hUc : Continuous U) (hZ0 : Z 0 = 0) (hU0 : U 0 = 0)
    (hE : ∀ s ∈ Icc 0 S, ‖exp ℝ ((-s) • C.transition h)‖ ≤ P)
    (hCount : ∀ e, ((C.faces e).card : ℝ)/h ≤ B)
    (hForce : ∀ e, |1-((C.faces e).card : ℝ)/h| ≤ δ)
    (hZ : ∀ s ∈ Ioo 0 S, HasDerivAt Z
      (fun e => 1-(∑ v ∈ C.faces e, cavityFaceWeight (Z s (C.left v))
         (Z s (C.right v)) (U s (C.selfMark v)) (U s (C.leftMark v))
           (U s (C.rightMark v)))/h+J s e) s)
    (hU : ∀ t ∈ Ioo 0 S, ∀ i, HasDerivAt (fun s => U s i) (w i*C.inside h Z U i t) t)
    (hUi : ∀ t ∈ Icc 0 S, ∀ i, IntervalIntegrable (fun s=>w i*C.inside h Z U i s) volume 0 t)
    (hZi : ∀ t ∈ Icc 0 S, IntervalIntegrable
      (fun s => (exp ℝ ((-(t-s)) • C.transition h)) (C.forcing h (Z s) (U s)+J s)) volume 0 t)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)+K) + 8*S/h < r) :
    ∀ t ∈ Icc 0 S, ‖Z t‖+‖U t‖ ≤ P*S*(δ+B*(3*(8*S/h)+400*r^2)+K) + 8*S/h := by
  let E := fun s : ℝ => exp ℝ ((-s) • C.transition h)
  apply private_gated_cavity_stability C Z U E J w hh hr0 hr hδ hB hP hS hZc hUc hK hJ hw hZ0 hU0
    hE hCount hForce _ _ hUi hZi hSmall
  · intro t ht
    have hZ' (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
        HasDerivAt Z ((-C.transition h) (Z s)+(C.forcing h (Z s) (U s)+J s)) s := by
      have he := hZ s ⟨hs.1,hs.2.trans_le ht.2⟩
      convert he using 1
      ext e
      rw [←add_assoc,Pi.add_apply,Pi.add_apply,ContinuousLinearMap.neg_apply,Pi.neg_apply,C.cavity_z_decomposition]
    have hZi' : IntervalIntegrable (fun s =>
        (exp ℝ ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s)+J s)) volume 0 t := by
      simpa only [smul_neg,← neg_smul] using hZi t ht
    have he := vector_duhamel_identity_interior (-C.transition h) Z
       (fun s => C.forcing h (Z s) (U s)+J s) t ht.1 hZc.continuousOn hZ' hZi'
    calc
      _ = (exp ℝ (t • (-C.transition h))) (Z 0) +
        ∫ s in (0 : ℝ)..t,
          (exp ℝ ((t-s) • (-C.transition h))) (C.forcing h (Z s) (U s)+J s) := he
      _ = _ := by rw [hZ0,map_zero,zero_add]; simp only [E,smul_neg,← neg_smul]
  · intro t ht i
    have hD : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt (fun s => U s i) (w i*C.inside h Z U i s) s := by
      intro s hs
      exact hU s ⟨hs.1,hs.2.trans_le ht.2⟩ i
    have hCont : ContinuousOn (fun s => U s i) (Icc 0 t) :=
      ((continuous_apply i).comp hUc).continuousOn
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hCont hD (hUi t ht i)
    rw [hU0,Pi.zero_apply,sub_zero] at he
    exact he.symm


end
end JSP960.BookJointSurvival

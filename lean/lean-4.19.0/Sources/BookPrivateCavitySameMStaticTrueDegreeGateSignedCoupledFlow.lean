module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCoupledAbsorb
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set MeasureTheory intervalIntegral NormedSpace
open scoped Interval
noncomputable section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem degree_gate_signed_coupled_flow_bound
    (A : V→L[ℝ] V) (z R : ℝ→V) (y J : ℝ→W)
    (P S α β γ δ f g : ℝ)
    (hP : 0≤P) (hS : 0≤S) (hβ : 0≤β) (hγ : 0≤γ)
    (hz : ContinuousOn z (Icc 0 S)) (hR : ContinuousOn R (Icc 0 S))
    (hy : ContinuousOn y (Icc 0 S)) (hJ : ContinuousOn J (Icc 0 S))
    (hz₀ : z 0=0) (hy₀ : y 0=0)
    (hDz : ∀ s∈Ioo 0 S,HasDerivAt z (A (z s)+R s) s)
    (hDy : ∀ s∈Ioo 0 S,HasDerivAt y (J s) s)
    (hOp : ∀ s∈Icc 0 S,‖exp ℝ (s • A)‖≤P)
    (hSource : ∀ Z Y : ℝ, (∀ s∈Icc 0 S,‖z s‖≤Z)→(∀ s∈Icc 0 S,‖y s‖≤Y)→
      (∀ s∈Icc 0 S,‖R s‖≤α*Z+β*Y+f) ∧ (∀ s∈Icc 0 S,‖J s‖≤γ*Z+δ*Y+g))
    (hsmall₁ : S*δ≤1/2) (hsmall₂ : P*S*(α+2*β*S*γ)≤1/2) :
    let B := 2*P*S*(f+2*β*S*g)
    (∀ s∈Icc 0 S,‖z s‖≤B) ∧ (∀ s∈Icc 0 S,‖y s‖≤2*S*(γ*B+g)) := by
  intro B
  have hN : (Icc (0:ℝ) S).Nonempty:=⟨0,le_rfl,hS⟩
  obtain ⟨t,ht,hMaxZ⟩ := isCompact_Icc.exists_isMaxOn hN hz.norm
  obtain ⟨u,hu,hMaxY⟩ := isCompact_Icc.exists_isMaxOn hN hy.norm
  let Z := ‖z t‖
  let Y := ‖y u‖
  have hzB (s : ℝ) (hs : s∈Icc 0 S) : ‖z s‖≤Z := hMaxZ hs
  have hyB (s : ℝ) (hs : s∈Icc 0 S) : ‖y s‖≤Y := hMaxY hs
  obtain ⟨hSrcZ,hSrcY⟩ := hSource Z Y hzB hyB
  have hSrcZ₀ : 0≤α*Z+β*Y+f := (norm_nonneg _).trans (hSrcZ 0 ⟨le_rfl,hS⟩)
  have hSrcY₀ : 0≤γ*Z+δ*Y+g := (norm_nonneg _).trans (hSrcY 0 ⟨le_rfl,hS⟩)
  have hSub (s : ℝ) (hs : s≤S) : Icc (0:ℝ) s⊆Icc 0 S :=
    fun _ hx=>⟨hx.1,hx.2.trans hs⟩
  have hfZ : Z≤P*S*(α*Z+β*Y+f) := by
    have hD := degree_gate_signed_duhamel_residual A z (fun _=>0) (fun _=>0) R t P (α*Z+β*Y+f)
      ht.1 hP hSrcZ₀ (hz.mono (hSub t ht.2)) continuous_const.continuousOn (hR.mono (hSub t ht.2))
      hz₀ (fun s hs=>by simpa using hDz s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (fun s _=>by simpa using (hasDerivAt_const s (0:V)))
      (fun s hs=>hOp s (hSub t ht.2 hs)) (fun s hs=>hSrcZ s (hSub t ht.2 hs))
    change ‖z t‖≤_
    exact (by simpa using hD : ‖z t‖≤P*t*(α*Z+β*Y+f)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hP) hSrcZ₀)
  have hfY : Y≤S*(γ*Z+δ*Y+g) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hy.mono (hSub u hu.2))
      (fun s hs=>hDy s ⟨hs.1,hs.2.trans_le hu.2⟩) ((hJ.mono (hSub u hu.2)).intervalIntegrable_of_Icc hu.1)
    rw [hy₀,sub_zero] at hFTC
    have hs (x : ℝ) (hx : x∈Ι (0:ℝ) u) : ‖J x‖≤γ*Z+δ*Y+g := hSrcY x (hSub u hu.2
      (by simpa only [uIcc_of_le hu.1] using uIoc_subset_uIcc hx))
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hs
    rw [hFTC,sub_zero,abs_of_nonneg hu.1] at hInt
    exact hInt.trans ((mul_le_mul_of_nonneg_left hu.2 hSrcY₀).trans_eq (mul_comm _ _))
  have hFinal := degree_gate_signed_coupled_absorb Z Y P S α β γ δ f g (norm_nonneg _) (norm_nonneg _)
    hP hS hβ hγ hfY hfZ hsmall₁ hsmall₂
  exact ⟨fun s hs=>(hzB s hs).trans hFinal.1,fun s hs=>(hyB s hs).trans hFinal.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

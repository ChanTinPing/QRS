module

public import TrueFourCycleEffectiveRelativeCoreFirstExit
public import TrueFourCycleEffectiveRelativeCoreAbsorptionDistinct
public import TrueFourCycleEffectiveRelativeCoreFixedGenerator
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

def effectiveCoreRelativeStop {V : Type*} [NormedAddCommGroup V]
    (z : ℝ→V) (y : ℝ→ℝ) (τ t : ℝ) : Prop :=
  ∀ s∈Icc 0 t, ‖z s‖≤τ ∧ y s≤τ

set_option maxHeartbeats 2600000 in
theorem effective_core_fixed_relative_bootstrap {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : V→L[ℝ] V) (z F : ℝ→V) (y : ℝ→ℝ) {S P C B G H τ : ℝ}
    (hS : 0≤S) (hP : 0≤P) (hC : 0≤C) (hB : 0≤B) (hG : 0≤G) (hH : 0≤H)
    (hB8 : B≤1/8) (hτ : 0<τ) (hτ1 : τ≤1)
    (hAbs : (P*S*C)*(H+2*τ)≤1/2)
    (hGate : max (4*B) (2*(P*S*C)*(G+8*B))<τ)
    (hz0 : z 0=0) (hy0 : y 0=0)
    (hz : Continuous z) (hy : Continuous y) (hy₀ : ∀ s∈Icc 0 S,0≤y s)
    (hOp : ∀ s∈Icc 0 S,‖NormedSpace.exp ℝ (s • A)‖≤P)
    (hDeriv : ∀ t∈Icc 0 S,effectiveCoreRelativeStop z y τ t →
        ContinuousOn F (Icc 0 t) ∧ ∀ s∈Ioo 0 t,HasDerivAt z (A (z s)+F s) s)
    (hErr : ∀ t∈Icc 0 S,effectiveCoreRelativeStop z y τ t →
      ∀ X Y : ℝ,(∀ s∈Icc 0 t,‖z s‖≤X ∧ y s≤Y) →
        (∀ s∈Icc 0 t,‖F s‖≤C*(G+H*X+Y+(X+Y)^2)) ∧
        (∀ s∈Icc 0 t,y s≤B*(1+X+Y))) :
    ∀ t∈Icc 0 S,‖z t‖≤2*(P*S*C)*(G+8*B) ∧ y t≤4*B := by
  let b := max (4*B) (2*(P*S*C)*(G+8*B))
  let f := fun s=>max ‖z s‖ (y s)
  have hf : Continuous f := hz.norm.max hy
  have hStop (t : ℝ) (ht : t∈Icc 0 S) (h : effectiveCoreRelativeStop z y τ t) :
      ‖z t‖≤2*(P*S*C)*(G+8*B) ∧ y t≤4*B := by
    obtain ⟨x,hx,hX⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) t).Nonempty from ⟨0,le_refl _,ht.1⟩) hz.norm.continuousOn
    obtain ⟨j,hj,hY⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) t).Nonempty from ⟨0,le_refl _,ht.1⟩) hy.continuousOn
    let X := ‖z x‖
    let Y := y j
    have hYX : 0≤Y := hy₀ j ⟨hj.1,hj.2.trans ht.2⟩
    have hBnd : ∀ s∈Icc 0 t,‖z s‖≤X ∧ y s≤Y := fun s hs=>⟨hX hs,hY hs⟩
    obtain ⟨hF,hD⟩ := hDeriv t ht h
    obtain ⟨hFErr,hYErr⟩ := hErr t ht h X Y hBnd
    have hXs : Icc 0 x⊆Icc 0 t := fun s hs=>⟨hs.1,hs.2.trans hx.2⟩
    have hXd : Ioo 0 x⊆Ioo 0 t := fun s hs=>⟨hs.1,lt_of_lt_of_le hs.2 hx.2⟩
    have hE : 0≤C*(G+H*X+Y+(X+Y)^2) := by unfold X; positivity
    have hDuh := effective_core_zero_initial_fixed_duhamel A z F hx.1 hP hE
      hz.continuousOn (hF.mono hXs) hz0
      (fun s hs=>hD s (hXd hs)) (fun s hs=>hOp s ⟨(hXs hs).1, (hXs hs).2.trans ht.2⟩)
      (fun s hs=>hFErr s (hXs hs))
    have hXE : X≤(P*S*C)*(G+H*X+Y+(X+Y)^2) := by
      refine hDuh.trans ?_
      have hXS : x≤S := hx.2.trans ht.2
      have hMain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXS hP) hE
      convert hMain using 1; ring
    obtain ⟨hYabs,hXabs⟩ := effective_core_relative_stopped_absorption_distinct
      (norm_nonneg _) hYX hB hB8 (h x hx).1 hτ1 (by positivity) (hYErr j hj) hXE hAbs
    have hYabs' : Y≤4*B := hYabs.trans (by
      have hX1 : X≤1 := (h x hx).1.trans hτ1
      nlinarith only [mul_le_mul_of_nonneg_left hX1 hB])
    exact ⟨(hX ⟨ht.1,le_rfl⟩).trans hXabs,(hY ⟨ht.1,le_rfl⟩).trans hYabs'⟩
  have hImprove (t : ℝ) (ht : t∈Icc 0 S) (h : ∀ s∈Icc 0 t,f s≤τ) : f t≤b := by
    have hS' : effectiveCoreRelativeStop z y τ t := fun s hs=>max_le_iff.mp (h s hs)
    obtain ⟨hZ,hY⟩ := hStop t ht hS'
    exact max_le (hZ.trans (le_max_right _ _)) (hY.trans (le_max_left _ _))
  have hT := effective_core_continuous_bootstrap hGate f hf (by simp [f,hz0,hy0,hτ]) hImprove
  exact fun t ht=>hStop t ht (fun s hs=>max_le_iff.mp ((hT s ⟨hs.1,hs.2.trans ht.2⟩).trans hGate.le))

#print axioms effective_core_fixed_relative_bootstrap
end
end JSP960.TrueFourCycle


module

public import TrueFourCycleEffectiveSharedSpokePathResources
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectivePathSpokeCov (m : Measure ℝ) (a b : ℝ) : ℝ :=
  offLifetimeTail m (max a b)*(1-offLifetimeTail m (min a b))

theorem effective_shared_spoke_fixed_path_convolution {I : Type*} {p q : ℕ}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (u v w : I) (x : Fin p→I) (y : Fin q→I)
    (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let L := EffectiveSpokePathLength p q
    let P := effectiveSpokeAssemble u v w x y
    let ν := effectiveLabelPathLifetimes P m r
    let W := effectiveLifetimeTransition m r
    (∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl) ν t s z
        ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      ∫ a,∫ b, if a<t ∧ b<s then
        (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
        (effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t *
          (effectiveLifetimeCentral r a (effectiveWalkTarget u x) w *
            effectivePathSpokeCov (m w) a b *
            effectiveLifetimeCentral r b (effectiveWalkTarget v y) w) *
          effectiveArmOrderedConvolution (effectiveWalkStep W v y) b s)
        else 0 ∂effectiveClock ∂effectiveClock := by
  dsimp only
  let P := effectiveSpokeAssemble u v w x y
  let ν := effectiveLabelPathLifetimes P m r
  let W := effectiveLifetimeTransition m r
  rw [effective_interior_spoke_conditional_arm_integral _ (fun _=>effectiveClock) ν t s]
  dsimp only
  have hU : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  obtain ⟨h0,h1,hm,hRL,hRR⟩ := effective_spoke_path_terminal_resources m r hSym u v w x y
  have hL := effective_spoke_path_step_left m r u v w x y
  have hR := effective_spoke_path_step_right m r hSym u v w x y
  dsimp only at h0 h1 hm hRL hRR hL hR
  apply integral_congr_ae
  filter_upwards [hU] with a ha
  apply integral_congr_ae
  filter_upwards [hU] with b hb
  obtain ⟨hL',hR'⟩ := effective_spoke_ordinary_arm_mass (L:=EffectiveSpokePathLength p q)
    (p:=p) (q:=q) (by dsimp [EffectiveSpokePathLength]; omega)
    (by dsimp [EffectiveSpokePathLength]; omega) ν t s a b
  rw [hL',hR',hL,hR,effectiveSpokeCenter]
  simp only [ν,P,h0,h1,hm,hRL,hRR]
  by_cases hab : a<t ∧ b<s
  · rw [ite_eq_left hab,ite_eq_left hab]
    rw [effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r u x)
        (effective_lifetime_walk_weight_abs m r u x) ha.1.le hab.1.le ht,
      effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r v y)
        (effective_lifetime_walk_weight_abs m r v y) hb.1.le hab.2.le hs]
    unfold effectiveLifetimeCentral effectivePathSpokeCov
    ring
  · simp only [ite_eq_right hab,zero_mul]

#print axioms effective_shared_spoke_fixed_path_convolution
end
end JSP960.TrueFourCycle

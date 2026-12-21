module

public import TrueFourCycleEffectiveSignedPrefixNativeRim
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

theorem effective_link_physical_time_mono {h : ℝ} (hh : 0<h) :
    Monotone (effectiveLinkPhysicalTime h) := by
  intro a b hab
  unfold effectiveLinkPhysicalTime
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _) (by positivity)

theorem effective_native_port_ordinary_generator
    (g : Graph) (u : GraphVertex g) {h : ℝ} (hh : 0<h) (s : ℝ)
    (θ : CutEdge g→ℝ→ℝ)
    (m : effectivePhysicalSpoke g u→Measure ℝ)
    (r : effectivePhysicalSpoke g u→effectivePhysicalSpoke g u→Measure ℝ)
    (hM : ∀ y,offLifetimeTail (m y) (effectiveLinkPhysicalTime h s) =
      Real.exp (-s)*θ y.1 s)
    (hR : ∀ x y,offLifetimeTail (r x y) (effectiveLinkPhysicalTime h s) =
      (h*Real.exp (-s))*effectiveNativeRimMatrix g u h θ s x y) :
    effectiveLinkPhaseRate h s • effectiveLifetimeTransition m r (effectiveLinkPhysicalTime h s) =
      effectiveWeightedLink (effectivePhysicalLink g u h)
        (effectivePhysicalArrivalRatio g u θ s) (effectivePhysicalRimRatio g u θ s) := by
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,effectiveLifetimeTransition,hM,hR]
  rw [←effective_native_rim_matrix_as_weight]
  calc
    _ = (effectiveNativeRimMatrix g u h θ s x y * θ y.1 s) *
        (Real.exp (-s)*(effectiveLinkPhaseRate h s*(h*Real.exp (-s)))) := by ring
    _ = _ := by rw [effective_single_rim_rate hh.ne',←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem effective_native_port_spoke_centre
    (g : Graph) (u : GraphVertex g) {h : ℝ} (hh : 0<h) (a b : ℝ)
    (θ : CutEdge g→ℝ→ℝ)
    (m : effectivePhysicalSpoke g u→Measure ℝ)
    (r : effectivePhysicalSpoke g u→effectivePhysicalSpoke g u→Measure ℝ)
    (hM : ∀ s ∈ ({a,b} : Set ℝ),∀ y,offLifetimeTail (m y) (effectiveLinkPhysicalTime h s) =
      Real.exp (-s)*θ y.1 s)
    (hR : ∀ s∈({a,b} : Set ℝ),∀ x y,offLifetimeTail (r x y) (effectiveLinkPhysicalTime h s) =
      (h*Real.exp (-s))*effectiveNativeRimMatrix g u h θ s x y) :
    (effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b) •
      effectiveSpokeCentralMatrix m r (effectiveLinkPhysicalTime h a) (effectiveLinkPhysicalTime h b) =
      effectiveNormalizedSpokeCentre (effectiveNativeRimMatrix g u h θ)
        (fun y s=>Real.exp (-s)*θ y.1 s) (a,b) := by
  let t := effectiveLinkPhysicalTime h
  let R := effectiveNativeRimMatrix g u h θ
  have ht : Monotone t := effective_link_physical_time_mono hh
  have hRa : effectiveLifetimeCentral r (t a)=(h*Real.exp (-a)) • R a := by
    ext x y; exact hR a (by simp) x y
  have hRb : effectiveLifetimeCentral r (t b)=(h*Real.exp (-b)) • R b := by
    ext x y; exact hR b (by simp) x y
  have hmX : max a b∈({a,b}:Set ℝ) := by rcases le_total a b with h|h <;> simp [h]
  have hmN : min a b∈({a,b}:Set ℝ) := by rcases le_total a b with h|h <;> simp [h]
  change (effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b) •
    (effectiveLifetimeCentral r (t a)*diagonal (fun i=>effectivePathSpokeCov (m i) (t a) (t b))*
      (effectiveLifetimeCentral r (t b))ᵀ) = _
  rw [hRa,hRb,effective_spoke_two_jacobians hh.ne']
  unfold effectivePathSpokeCov effectiveNormalizedSpokeCentre
  have hTail (s : ℝ) (hs : s ∈ ({a,b}:Set ℝ)) (y) :
      offLifetimeTail (m y) (t s) = Real.exp (-s)*θ y.1 s := hM s hs y
  simp_rw [←ht.map_max,←ht.map_min,hTail (max a b) hmX,hTail (min a b) hmN]
  rfl

#print axioms effective_native_port_spoke_centre
end
end JSP960.TrueFourCycle


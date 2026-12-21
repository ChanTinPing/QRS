module

public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveSpokeAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveBoundaryAmplitude
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- The deficit-free main bill really used by the core rebase is
polynomial in the two phase caps, times one bare D^-1 per moved link.
The independently duplicated part is excluded from this statement. -/
theorem effective_proxy_trim_positive_main_word {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ)
    (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let P := 2*(U+V+U*V)
    let Q := 2*min U V
    effectiveProxyPositiveMainBill μ ν t s ≤
      (((L+1:ℕ):ℝ)*P+(L:ℝ)*Q)*(D⁻¹)^L := by
  intro μ t s P Q
  have hUV : 0≤U*V := mul_nonneg hU hV
  have hExp : Real.exp (-(U+V))*Real.exp (U+V)=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hP (k : Fin (L+1)) :
      effectiveProxyProbeProbability μ ν k.val (L-k.val) t s≤P*(D⁻¹)^L := by
    by_cases h0 : k.val=0
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
      have H := (effective_proxy_trim_positive_boundary_word_amplitudes ν hD hU hV
        hκ hκL ht hs hQ).2
      apply (show _≤(2*V)*(D⁻¹)^(p+1) from by simpa [h0] using H).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold P
      linarith
    · by_cases h1 : k.val=L
      · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
        have H := (effective_proxy_trim_positive_boundary_word_amplitudes ν hD hU hV
          hκ hκL ht hs hQ).1
        apply (show _≤(2*U)*(D⁻¹)^(p+1) from by simpa [h1] using H).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold P
        linarith
      · let p := k.val-1
        let q := L-k.val-1
        have hk : k.val≤L := Nat.le_of_lt_succ k.isLt
        have ha : p+1=k.val := by dsimp [p]; omega
        have hb : q+1=L-k.val := by dsimp [q]; omega
        have he : p+1+(q+1)=L := by rw [ha,hb]; omega
        have H := effective_proxy_trim_positive_spoke_word_amplitude he ν hD hU hV
          hκ hκL ht hs hQ
        rw [ha,hb] at H
        refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        calc
          _ ≤ (2*Real.exp (-(U+V)))*(U*V*Real.exp (U+V)) :=
            mul_le_mul_of_nonneg_left (effective_proxy_repeat_spoke_phase_cost_le _ _ hU hV)
              (by positivity)
          _ = 2*(U*V) := by
            rw [show (2*Real.exp (-(U+V)))*(U*V*Real.exp (U+V))=
              (2*(U*V))*(Real.exp (-(U+V))*Real.exp (U+V)) by ring,hExp,mul_one]
          _ ≤ P := by unfold P; linarith
  have hQ' (k : Fin L) :
      effectiveProxyProbeProbability μ ν (k.val+1) (k.rev.val+1) t s≤Q*(D⁻¹)^L := by
    refine (effective_proxy_repeat_face_word_amplitude k ν hD hU hV hκ hκL ht hs hQ).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ (2*Real.exp (-(U+V)))*(min U V*Real.exp (U+V)) :=
        mul_le_mul_of_nonneg_left (effective_proxy_repeat_face_phase_cost_le _ _ hU hV)
          (by positivity)
      _ = Q := by
        unfold Q
        rw [show (2*Real.exp (-(U+V)))*(min U V*Real.exp (U+V))=
          (2*min U V)*(Real.exp (-(U+V))*Real.exp (U+V)) by ring,hExp,mul_one]
  unfold effectiveProxyPositiveMainBill
  calc
    _ ≤ (∑ _ : Fin (L+1),P*(D⁻¹)^L)+(∑ _ : Fin L,Q*(D⁻¹)^L) :=
      add_le_add (sum_le_sum fun k _=>hP k) (sum_le_sum fun k _=>hQ' k)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms effective_proxy_trim_positive_main_word
end
end JSP960.TrueFourCycle

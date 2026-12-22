module

public import TrueFourCycleRestorePackedInnerLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators Classical
noncomputable section

def restoreHomogeneousMarkScore (l : Finset (Fin 4)) (D c t s : ℝ) (onL onR : Bool) : ℝ :=
  let v (i : Fin 4) := if i∈l then benchmark D 1 else 0
  let Q := benchmark D 1
  let C (u : ℝ) := (-(Q^2)*benchmark D u+2*c*Q*(benchmark D u)^2)
  (if onL then C t*((v 2-c)*(v 3-c)) else 0)+
    (if onR then C s*((v 0-c)*(v 1-c)) else 0)+
    (if onL && onR then Q^4*benchmark D (max t s) else 0)

theorem restore_benchmark_antitone_nonneg (D t s : ℝ) (hD : 0<D) (ht : 0≤t) (h : t≤s) :
    benchmark D s≤benchmark D t := by
  simp only [benchmark]
  apply inv_anti₀ (Real.sqrt_pos.mpr (by nlinarith only [mul_nonneg hD.le ht]))
  apply Real.sqrt_le_sqrt
  nlinarith only [mul_le_mul_of_nonneg_left h hD.le]

/-- Pointwise in the actual two marks, the full heterogeneous
    conditioned mean has the signed ordinary model plus a relative
    monomial error and a separate full-diamond center correction. -/
theorem restore_packed_inner_calibrated
    (ν : RestorePorts→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Finset (Fin 4)) (c D ε t s : ℝ) (onL onR : Bool)
    (hD : 0<D) (hc : c∈Icc (0:ℝ) 1) (hcQ : c≤2*benchmark D 1)
    (hε : ε∈Icc (0:ℝ) (1/10))
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (hKL : onL=true → restoreLeftPair⊆l) (hKR : onR=true → restoreRightPair⊆l)
    (hMissing : ∀ᵐ z : RestorePorts→ℝ ∂(Measure.pi ν),∀ i∉l,z (.inl i)=0)
    (hNull : ∀ i∉l,∀ u∈Icc (0:ℝ) 1,offLifetimeTail (ν (.inl i)) u=0)
    (hRel : ∀ i,∀ u∈Icc (0:ℝ) 1,((∃ a∈l,i=.inl a) ∨ i=.inr ()) →
        |offLifetimeTail (ν i) u-benchmark D u|≤ε*benchmark D u) :
    let P (z : RestorePorts→ℝ) :=
      restorePackedRimScore c (fun i=>decide (i∈l)) (fun i=>z (.inl i)) (z (.inr ())) t s onL onR
    |(∫ z,P z ∂(Measure.pi ν))-restoreHomogeneousMarkScore l D c t s onL onR|≤
      3000*ε*c^(4-l.card)*(benchmark D 1)^l.card*((if onL then benchmark D t else 0)+(if onR then benchmark D s else 0))+
        (if onL && onR then 4*c else 0) := by
  intro P
  let f := fun (i : RestorePorts) (r : Option ℝ)=>restoreCutLaw (ν i) r
  let Q := benchmark D 1
  let y := restoreSupportedBenchmarkCut l D
  let ML := if onL then restoreGateInnerPolynomial c restoreLeftPair (restoreGateProbe restoreLeftPair t) f else 0
  let MR := if onR then restoreGateInnerPolynomial c restoreRightPair (restoreGateProbe restoreRightPair s) f else 0
  let MC := if onL && onR then ∏ i,restoreCutLaw (ν i) (restoreFullInteractionCut t s i) else 0
  let HL := if onL then restoreGateInnerPolynomial c restoreLeftPair (restoreGateProbe restoreLeftPair t) y else 0
  let HR := if onR then restoreGateInnerPolynomial c restoreRightPair (restoreGateProbe restoreRightPair s) y else 0
  let HC := if onL && onR then Q^4*benchmark D (max t s) else 0
  let A := ε*c^(4-l.card)*Q^l.card
  have hQt := (benchmark_pos hD.le ht.1).le
  have hQs := (benchmark_pos hD.le hs.1).le
  have hA : 0≤A := by
    unfold A Q
    exact mul_nonneg (mul_nonneg hε.1 (pow_nonneg hc.1 _)) (pow_nonneg (benchmark_pos hD.le zero_le_one).le _)
  have hI : |(∫ z,P z ∂(Measure.pi ν))-(ML+MR+MC)| ≤ (if onL && onR then 4*c else 0) :=
    restore_packed_inner_signed_mean ν l c t s hc ht.2 hs.2 onL onR hMissing
  have hL : |ML-HL|≤2560*A*(if onL then benchmark D t else 0) := by
    cases h : onL
    · simp only [ML,HL,h,Bool.false_eq_true,ite_false,sub_self,abs_zero,mul_zero,le_refl]
    · simpa only [A,Q,ML,HL,h,ite_true,mul_assoc] using restore_gate_probe_calibrated_at_mark
        restoreLeftPair l (hKL h) ν c D ε t hD hc.1 hcQ hε.1 hε.2 ht hNull hRel
  have hR : |MR-HR|≤2560*A*(if onR then benchmark D s else 0) := by
    cases h : onR
    · simp only [MR,HR,h,Bool.false_eq_true,ite_false,sub_self,abs_zero,mul_zero,le_refl]
    · simpa only [A,Q,MR,HR,h,ite_true,mul_assoc] using restore_gate_probe_calibrated_at_mark
        restoreRightPair l (hKR h) ν c D ε s hD hc.1 hcQ hε.1 hε.2 hs hNull hRel
  have hJ : |MC-HC|≤160*A*(if onL then benchmark D t else 0) := by
    by_cases h : onL && onR
    · obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp h
      have hFull : l=Finset.univ := Finset.eq_univ_of_forall (fun i=>by
        fin_cases i
        exacts [hKL hL (by decide),hKL hL (by decide),hKR hR (by decide),hKR hR (by decide)])
      have hCal (i : RestorePorts) (u : ℝ) (hu : restoreFullInteractionCut t s i=some u) :
          |offLifetimeTail (ν i) u-benchmark D u|≤ε*benchmark D u := by
        have hU : u∈Icc (0:ℝ) 1 := by
          cases i with
          | inl i => have he : 1=u := Option.some.inj hu; exact he ▸ ⟨zero_le_one,le_rfl⟩
          | inr i => have he : max t s=u := Option.some.inj hu
                     exact he ▸ ⟨ht.1.trans (le_max_left _ _),max_le ht.2 hs.2⟩
        apply hRel i u hU
        cases i with
        | inl i => exact Or.inl ⟨i,by simp [hFull],rfl⟩
        | inr i => cases i; exact Or.inr rfl
      have hCut (i : RestorePorts) (u : ℝ) (hu : restoreFullInteractionCut t s i=some u) :
          u∈Icc (0:ℝ) 1 := by
        cases i with
        | inl i => have h : 1=u := Option.some.inj hu; exact h ▸ ⟨zero_le_one,le_rfl⟩
        | inr i => have h : max t s=u := Option.some.inj hu
                   exact h ▸ ⟨ht.1.trans (le_max_left _ _),max_le ht.2 hs.2⟩
      have hB := restore_literal_probe_rebase (Finset.univ : Finset (Fin 4)) Finset.univ Finset.univ
        (subset_univ _) (subset_univ _) ν (restoreFullInteractionCut t s) (max t s) D c ε
        hD hc.1 hcQ hε.1 hε.2 (by simp [restoreFullInteractionCut]) rfl hCut (fun _ _=>rfl) hCal
      have hBe : (∏ i,restoreBenchmarkCut D (restoreFullInteractionCut t s i)) =
          Q^4*benchmark D (max t s) := by
        rw [Fintype.prod_sum_type]
        simp [restoreBenchmarkCut,restoreFullInteractionCut,Q]
      have hPay : |MC-HC|≤160*A*benchmark D (max t s) := by
        simp only [MC,HC,ite_eq_left h,A,hFull,card_univ,Fintype.card_fin,tsub_self,pow_zero,mul_one]
        simpa only [hBe,card_univ,Fintype.card_fin,tsub_self,pow_zero,mul_one,one_mul,mul_assoc] using hB
      rw [ite_eq_left hL]
      exact hPay.trans (mul_le_mul_of_nonneg_left
        (restore_benchmark_antitone_nonneg D t _ hD ht.1 (le_max_left _ _)) (by positivity))
    · simp only [MC,HC,ite_eq_right h,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hA)
        (by cases onL <;> simp [hQt])
  have hModel : restoreHomogeneousMarkScore l D c t s onL onR=HL+HR+HC := by
    unfold restoreHomogeneousMarkScore
    have hL₀ : (if onL then (-(Q^2)*benchmark D t+2*c*Q*(benchmark D t)^2)*
        (((if (2:Fin 4)∈l then Q else 0)-c)*((if (3:Fin 4)∈l then Q else 0)-c)) else 0)=HL := by
      cases h : onL
      · simp [HL,h]
      · simpa only [HL,h,ite_true,restoreLeftPair] using
          (restore_one_gate_left_scalar l (hKL h (by decide)) (hKL h (by decide)) D c t ht.2).symm
    have hR₀ : (if onR then (-(Q^2)*benchmark D s+2*c*Q*(benchmark D s)^2)*
        (((if (0:Fin 4)∈l then Q else 0)-c)*((if (1:Fin 4)∈l then Q else 0)-c)) else 0)=HR := by
      cases h : onR
      · simp [HR,h]
      · simpa only [HR,h,ite_true,restoreRightPair] using
          (restore_one_gate_right_scalar l (hKR h (by decide)) (hKR h (by decide)) D c s hs.2).symm
    dsimp only
    rw [hL₀,hR₀]
  rw [hModel]
  have hD' := abs_add_le (∫ z,P z ∂(Measure.pi ν)-(ML+MR+MC)) ((ML+MR+MC)-(HL+HR+HC))
  have hT : |(ML+MR+MC)-(HL+HR+HC)| ≤(2560*A*(if onL then benchmark D t else 0)+2560*A*(if onR then benchmark D s else 0))+
      160*A*(if onL then benchmark D t else 0) := by
    rw [show ML+MR+MC-(HL+HR+HC)=(ML-HL)+(MR-HR)+(MC-HC) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hL hR)) hJ)
  rw [sub_add_sub_cancel] at hD'
  refine hD'.trans ((add_le_add hI hT).trans ?_)
  rw [show 3000*ε*c^(4-l.card)*(benchmark D 1)^l.card=3000*A by unfold A Q; ring]
  change _≤3000*A*((if onL then benchmark D t else 0)+(if onR then benchmark D s else 0))+_
  have hL0 : 0≤(if onL then benchmark D t else 0) := by cases onL <;> simp [hQt]
  have hR0 : 0≤(if onR then benchmark D s else 0) := by cases onR <;> simp [hQs]
  nlinarith only [mul_nonneg hA hL0,mul_nonneg hA hR0]

end
end JSP960.TrueFourCycle

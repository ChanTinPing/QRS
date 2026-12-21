module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWTV
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 800000 in
theorem native_0795_reference_pgw_option_tv (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∃ η>0, ∀ᶠ R : ℝ in atTop, ∀ (r M : ℕ) (K : Finset ℕ) (q μ : ℝ) (hq : 0<q) (h1 : q<1),
      let c := (r:ℝ)*q
      let δ := R^(-41/200:ℝ)
      R/2≤(r:ℝ) → R^(21/100:ℝ)≤(M:ℝ) →
      0≤μ → δ/128≤1-c → 1-c≤3*δ → δ/128≤1-μ → |μ-c|≤η*δ →
      ∀ (Q : FiniteLaw (Option (NativeLabelledCycleBlock r))) (good : NativeLabelledCycleBlock r→Prop),
      (∀ C,good C→NativePGWGoodKey K C ∧ (C.1.card:ℝ)≤A*R^(41/100:ℝ) ∧
        Q.mass (some C)≤referencePGWWeight r C.1.card μ (referencePGWIntensity μ (M-3))) →
      failMass Q (fun x=>∃ C,x=some C ∧ good C)≤ε/2 →
      EventTVBound (mapLaw (nativeReferenceCycleKeyLaw r K q hq h1) some).mass Q.mass ε := by
  let τ := min (ε/4) (1/4)
  have hτ : 0<τ := lt_min (by positivity) (by norm_num)
  have hτε : 2*τ≤ε/2 := by
    have h := min_le_left (ε/4) (1/4)
    linarith only [h]
  have hτ1 : 0≤1-τ := by
    have h := min_le_right (ε/4) (1/4)
    linarith only [h]
  obtain ⟨η,hη,hRatio⟩ := reference_pgw_ratio_eventual A τ hA hτ
  refine ⟨η,hη,?_⟩
  filter_upwards [hRatio,native_0795_reference_atom_literal A τ hA hτ] with R hRatio hAtom
  intro r M K q μ hq h1 c δ hr hM hμ hc hC hMμ hD Q good hGood hFail
  have hLower (C : NativeLabelledCycleBlock r) (hG : good C) :
      (1-2*τ)*Q.mass (some C)≤(nativeReferenceCycleKeyLaw r K q hq h1).mass C := by
    obtain ⟨⟨hPairs,hTF,hKey,hCount⟩,hSize,hMass⟩ := hGood C hG
    obtain ⟨w,hW,hEq⟩ := native_cycle_pair_bits_key_witness r K C hPairs hTF hKey
    have hWAtom := hAtom r M K w q hq h1 hW
    dsimp only at hWAtom
    rw [hEq] at hWAtom
    have hA' := hWAtom hr hSize hM hc hCount
    have hR := (hMass.trans (hRatio r C.1.card (M-3) q μ hr hSize hq hμ hc hC hMμ hD))
    let B := referencePGWBaseWeight C.1.card q c (referencePGWIntensity c (M-3))
    change Q.mass (some C)≤B*Real.exp τ at hR
    have hb : (1-τ)*B≤eventProb (nativeERResidualLabelledLaw r q hq h1)
        (fun E=>nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E) := by
      unfold B referencePGWBaseWeight referencePGWIntensity
      simpa [mul_assoc,c] using hA'
    have hQB : (1-τ)*Q.mass (some C)≤B := by
      have h₁ : 1-τ≤Real.exp (-τ) := by linarith only [Real.add_one_le_exp (-τ)]
      calc
        _ ≤ Real.exp (-τ)*Q.mass (some C) := mul_le_mul_of_nonneg_right h₁ (Q.nonneg C)
        _ ≤ Real.exp (-τ)*(B*Real.exp τ) := mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _)
        _ = _ := by rw [mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    calc
      _ ≤ (1-τ)*((1-τ)*Q.mass (some C)) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg τ]) (Q.nonneg C)
      _ ≤ (1-τ)*B := mul_le_mul_of_nonneg_left hQB hτ1
      _ ≤ _ := hb.trans (by
        unfold nativeReferenceCycleKeyLaw
        rw [native_finite_key_mass]
        exact eventProb_mono _ _ _ (fun _ hx=>hx.1))
  let P := nativeReferenceCycleKeyLaw r K q hq h1
  have hShift (C : NativeLabelledCycleBlock r) : (mapLaw P some).mass (some C)=P.mass C := by
    rw [native_finite_key_mass]
    simp only [Option.some.injEq,native_eventProb_atom_mass]
  have hLower' (x : Option (NativeLabelledCycleBlock r)) (hx : ∃ C,x=some C∧good C) :
      (1-2*τ)*Q.mass x≤(mapLaw P some).mass x := by
    obtain ⟨C,rfl,hC⟩ := hx
    rw [hShift]
    exact hLower C hC
  have hTV := eventTV_of_lower_likelihood_on_plant
    (mapLaw P some) Q (fun x=>∃ C,x=some C∧good C) (2*τ) (by positivity) hLower' 
  intro S
  exact (hTV S).trans (by linarith only [hτε,hFail])

#print axioms native_0795_reference_pgw_option_tv
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateNativeMixedMaskScales
@[expose] public section

/-! A single polynomial budget covering growable triangular query
scaffolds, both sparse masks and masks with a small hidden complement. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Filter
open scoped Topology
noncomputable section

theorem native_mixed_mask_exponent_tends_at_growth
    (r : ℕ→ℕ) (M : (n : ℕ)→Finset (Finset (Fin (r n)))) (q : ℕ→ℝ)
    (C α β : ℝ) (hC : 0≤C) (h₅ : β+2*α<5/2) (h₄ : β+α<2)
    (hG : ∀ᶠ n : ℕ in atTop,
      0≤q n ∧ q n≤1/2 ∧ q n≤C*(n:ℝ)^(-1/2:ℝ) ∧
        (r n:ℝ)≤(n:ℝ)^α ∧
        (nativeMaskFootprint (univ : Finset (Fin (r n))) (M n):ℝ)≤(n:ℝ)^β) :
    Tendsto (fun n=>nativeMixedMaskExponent (univ : Finset (Fin (r n))) (M n) (q n)) atTop (𝓝 0) := by
  let g (n : ℕ) := 24*C^5*(n:ℝ)^(β+2*α-5/2)+4*C^4*(n:ℝ)^(β+α-2)
  have h5 : Tendsto (fun n : ℕ=>(n:ℝ)^(β+2*α-5/2)) atTop (𝓝 0) := by
    simpa only [show -(5/2-(β+2*α))=β+2*α-5/2 by ring] using!
      ((tendsto_rpow_neg_atTop (sub_pos.mpr h₅)).comp tendsto_natCast_atTop_atTop)
  have h4 : Tendsto (fun n : ℕ=>(n:ℝ)^(β+α-2)) atTop (𝓝 0) := by
    simpa only [show -(2-(β+α))=β+α-2 by ring] using!
      ((tendsto_rpow_neg_atTop (sub_pos.mpr h₄)).comp tendsto_natCast_atTop_atTop)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,mul_zero,add_zero] using (h5.const_mul (24*C^5)).add (h4.const_mul (4*C^4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards [hG] with n hn
    unfold nativeMixedMaskExponent
    have hp : 0≤q n := hn.1
    have hq : q n≤1 := hn.2.1.trans (by norm_num)
    exact div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hp hq))
  · filter_upwards [hG,eventually_ge_atTop (1:ℕ)] with n hn hN
    exact native_mixed_mask_log_polynomial univ (M n) n (q n) C α β hN hn.1 hn.2.1 hC
      (by simpa only [Finset.card_univ,Fintype.card_fin] using hn.2.2.2.1) hn.2.2.2.2 hn.2.2.1

theorem native_masked_reference_tv_at_growth
    (r : ℕ→ℕ) (M : (n : ℕ)→Finset (Finset (Fin (r n)))) (q : ℕ→ℝ)
    (hq : ∀ n,0<q n) (h1 : ∀ n,q n<1)
    (hM : ∀ n,M n⊆(univ : Finset (Fin (r n))).powersetCard 2)
    (C α β : ℝ) (hC : 0≤C) (h₅ : β+2*α<5/2) (h₄ : β+α<2)
    (hG : ∀ᶠ n : ℕ in atTop,
      q n≤1/2 ∧ q n≤C*(n:ℝ)^(-1/2:ℝ) ∧ (r n:ℝ)≤(n:ℝ)^α ∧
        (nativeMaskFootprint (univ : Finset (Fin (r n))) (M n):ℝ)≤(n:ℝ)^β) :
    Tendsto (fun n=>
      let P := mapLaw (nativeERResidualOrdinalLaw (r n) (q n) (hq n) (h1 n))
        (nativeAdjacencyMaskProjection (M n))
      let A := bitField (E:=↥(M n)) (q n) (hq n).le (h1 n).le
      let Q := nativeVetoNormalizedLaw A (nativeVisibleMaskGood univ (M n))
        (native_visible_constraints_positive univ (M n) (q n) (hq n) (h1 n))
      halfMassL1 P Q) atTop (𝓝 0) := by
  have hGood : ∀ᶠ n : ℕ in atTop,
      0≤q n ∧ q n≤1/2 ∧ q n≤C*(n:ℝ)^(-1/2:ℝ) ∧
        (r n:ℝ)≤(n:ℝ)^α ∧ (nativeMaskFootprint (univ : Finset (Fin (r n))) (M n):ℝ)≤(n:ℝ)^β :=
    hG.mono (fun n h=>⟨(hq n).le,h⟩)
  have hij := native_mask_tv_error_tendsto _
    (native_mixed_mask_exponent_tends_at_growth r M q C α β hC h₅ h₄ hGood)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hij
  · exact Eventually.of_forall (fun _=>halfMassL1_nonneg _ _)
  · apply Eventually.of_forall
    intro n
    obtain ⟨_,h⟩ := native_tf_reference_adjacency_mask_mixed (r n) (M n) (hM n) (q n) (hq n) (h1 n)
    exact halfMassL1_le_of_EventTV _ _ _ h

#print axioms native_mixed_mask_exponent_tends_at_growth
#print axioms native_masked_reference_tv_at_growth
end
end JSP960.CriticalQuery.FixedSample

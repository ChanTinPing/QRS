module

public import CriticalQueryTrueResidualForestSpectralCut
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_spectral_core (H : Finset X) (A : X→X→ℝ) (q L : ℝ)
    (hSize : 8≤H.card) (hQ : 0<q)
    (hGap : 128*L^2≤(q*H.card)^2)
    (hA : ∀ x∈H,∀ y∈H,0≤A x y)
    (hOp : ∀ f : X→ℝ, forestSq H (forestKernelApply H (fun x y=>A x y-q) f)≤
      L^2*forestSq H f) :
    ∃ K⊆H, (∀ x∈K,q*H.card/2≤forestHostDegree K A x) ∧
      ((H\K).card:ℝ)*(q*H.card)^2≤16*L^2*H.card := by
  let d := q*H.card
  have hN : 0<(H.card:ℝ) := by exact_mod_cast (show 0<H.card by omega)
  have hd : 0<d := mul_pos hQ hN
  have hGo (K : Finset X) (hK : K⊆H)
      (hSmall : 4*(H\K).card≤H.card)
      (hKeep : ∀ x∈H\K,forestHostDegree K A x≤d/2) :
      ∃ K'⊆H, (∀ x∈K',d/2≤forestHostDegree K' A x) ∧
        ((H\K').card:ℝ)*d^2≤16*L^2*H.card := by
    induction K using Finset.strongInductionOn
    rename_i K ih
    have hDouble : H\(H\K)=K := Finset.sdiff_sdiff_eq_self hK
    have hBound := forest_spectral_small_removed_set H (H\K) sdiff_subset A q L hQ hOp hSmall
      (by rw [hDouble]; simpa [forestHostDegree,sum_const,nsmul_eq_mul,d] using sum_le_sum hKeep)
    by_cases h : ∀ x∈K,d/2≤forestHostDegree K A x
    · exact ⟨K,hK,h,hBound⟩
    have hx : ∃ x∈K,forestHostDegree K A x<d/2 := by
      push Not at h
      exact h
    obtain ⟨x,hxK,hxD⟩ := hx
    let J := K.erase x
    have hJK : J⊆K := erase_subset _ _
    have hJ : J⊆H := hJK.trans hK
    have hκ : (H\J).card=(H\K).card+1 := by
      rw [card_sdiff_of_subset hJ,card_sdiff_of_subset hK,card_erase_of_mem hxK]
      have hh := card_le_card hK
      have h1 : 1≤K.card := by simpa using card_pos.mpr ⟨x,hxK⟩
      omega
    have hBound8 : 8*(H\K).card≤H.card := by
      have hR : (8:ℝ)*((H\K).card:ℝ)≤(H.card:ℝ) := by
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
        have hRate := mul_le_mul_of_nonneg_right hGap hN.le
        change ((H\K).card:ℝ)*d^2≤_ at hBound
        change 128*L^2*(H.card:ℝ)≤d^2*(H.card:ℝ) at hRate
        linarith only [hBound,hRate]
      exact_mod_cast hR
    have hSmallJ : 4*(H\J).card≤H.card := by rw [hκ]; omega
    have hKeepJ (y : X) (hy : y∈H\J) : forestHostDegree J A y≤d/2 := by
      have hyH := (mem_sdiff.mp hy).1
      have hM : forestHostDegree J A y≤forestHostDegree K A y :=
        sum_le_sum_of_subset_of_nonneg hJK (fun a ha _=>hA y hyH a (hK ha))
      by_cases hyx : y=x
      · subst y
        exact hM.trans hxD.le
      · have hyK : y∉K := by
          intro hyK
          exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hyx,hyK⟩)
        exact hM.trans (hKeep y (mem_sdiff.mpr ⟨hyH,hyK⟩))
    exact ih J (erase_ssubset hxK) hJ hSmallJ hKeepJ
  exact hGo H Subset.rfl (by simp) (by simp)
end
end JSP960.CriticalQuery.FixedSample

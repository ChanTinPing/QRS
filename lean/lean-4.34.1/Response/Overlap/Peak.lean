module

public import Response.Overlap.Debt
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {r k c u : ℝ}
theorem peak (j : I) (hx : ∀ i, 0 ≤ x i) (hj : 1/2 < x j)
    (hk : 1000 ≤ k) (hc : 0 < c) (hu : mass x (univ.erase j) = u)
    (ht : 100*c*exp (2/c)*u ≤ 0.05)
    (h : r ≤ 0.52/(k-1) - c*debt x j (u/(k-1)) -
      if 16 < (k-1)*u then 0.95*u else 0) :
    Peak k x r j := by
  have hm : 0 < k-1 := by linarith
  have hk' : 0 < k := by linarith
  have hub (T : Finset I) (he : j ∉ T) : mass x T ≤ u := by
    rw [← hu]
    exact sum_le_sum_of_subset_of_nonneg (subset_erase.mpr ⟨subset_univ _,he⟩)
      fun i _ _ => hx i
  have hu' : 0 ≤ u := by simpa [mass] using hub ∅ (by simp)
  have hn : 0 ≤ debt x j (u/(k-1)) := by
    rcases hu'.eq_or_lt with hz|hp
    · have hz' (i) (hi : i ∈ univ.erase j) : x i = 0 := by
        apply le_antisymm _ (hx i)
        simpa [mass,hz] using hub {i} (by simp [(mem_erase.mp hi).1.symm])
      apply sum_nonneg
      intro i hi
      simp [divCost,hz' i hi,← hz]
    exact debt_nonneg _ hx (by positivity)
  have h1 : r + c*debt x j (u/(k-1)) ≤ 0.52/(k-1) := by split at h <;> linarith
  refine ⟨hj,?_,?_⟩
  · intro T hT
    have h3 := hub T hT
    have h4 : r + 0.88 * mass x T ≤ (0.52 + 0.88*16)/(k-1) := by
      rw [add_div, mul_div_assoc]
      split at h
      · linarith [mul_nonneg hc.le hn,show 0 < 16/(k-1) by positivity]
      rename_i ha
      have hw : u ≤ 16/(k-1) := (le_div_iff₀ hm).mpr (by linarith)
      linarith [mul_nonneg hc.le hn]
    have h5 : k * ((0.52+0.88*16)/(k-1)) ≤ 16 := by
      rw [← mul_div_assoc]; apply (div_le_iff₀ hm).mpr; linarith
    linarith [mul_le_mul_of_nonneg_left h4 hk'.le]
  intro T hT hcard
  have h3 : 2*mass x T ≤ c*debt x j (u/(k-1)) + 0.05/(k-1) := by
    rcases hu'.eq_or_lt with hz|hp
    · linarith [hub T hT,mul_nonneg hc.le hn,show 0 < 0.05/(k-1) by positivity]
    have a := mul_le_mul_of_nonneg_left (debt_test j hx
      (by positivity : 0 < u/(k-1)) (2/c) T hT) hc.le
    have b : c * (T.card * (u/(k-1)*(exp (2/c) - 1))) ≤ 0.05/(k-1) := by
      rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hm).mpr
      have hcard' : (T.card:ℝ) ≤ 100 := by exact_mod_cast hcard
      apply le_trans _ ht
      have hpos : 0 ≤ u * (exp (2/c) - 1) :=
        mul_nonneg hp.le (sub_nonneg.mpr (one_le_exp (by positivity)))
      calc
        _ ≤ c * (100 * (u * exp (2/c))) := by gcongr; linarith
        _ = _ := by ring
    have e : c*(2/c*mass x T) = 2*mass x T := by field_simp
    linarith
  have h4 : r + 2*mass x T ≤ 0.57/(k-1) := by
    rw [show (0.57:ℝ) = 0.52+0.05 by norm_num,add_div]
    linarith
  have h5 : k * (0.57/(k-1)) ≤ 0.6 := by
    rw [← mul_div_assoc]; apply (div_le_iff₀ hm).mpr; linarith
  linarith [mul_le_mul_of_nonneg_left h4 hk'.le]
end Response.Overlap

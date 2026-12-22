module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegODE
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

theorem degree_gate_nohit_prod_lower {ι : Type*} (A : Finset ι) (f : ι→ℝ)
    (hf : ∀ q∈A,0≤f q ∧ f q≤1) :
    1-(∑ q∈A,f q) ≤ ∏ q∈A,(1-f q) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert q A hq ih =>
    have hqa := hf q (mem_insert_self _ _)
    have hRest (q' : ι) (hq' : q'∈A) := hf q' (mem_insert_of_mem hq')
    have hB := mul_le_mul_of_nonneg_left (ih hRest) (sub_nonneg.mpr hqa.2)
    have h0 : 0≤∑ j∈A,f j := sum_nonneg (fun j hj=>(hRest j hj).1)
    have hP := mul_nonneg hqa.1 h0
    rw [sum_insert hq,prod_insert hq]
    nlinarith only [hB,hP]

/-- Removing up to k selected factors of small regular hit probability
manufactures only relative O(kρ) error, independently of a possible zero
atom. This operates on the regular products, not a ratio by 1−a. -/
theorem degree_gate_remove_regular_factors {ι : Type*} (A D : Finset ι) (hD : D⊆A) (f : ι→ℝ)
    (ρ : ℝ) (hf : ∀ q∈A,0≤f q ∧ f q≤1) (hSmall : ∀ q∈D,f q≤ρ)
    (hρ : (D.card:ℝ)*ρ≤1/2) :
    let full := ∏ q∈A,(1-f q)
    let off := ∏ q∈A\D,(1-f q)
    full≤off ∧ off≤(1+2*(D.card:ℝ)*ρ)*full := by
  intro full off
  let removed := ∏ q∈D,(1-f q)
  have hEq : off*removed=full := prod_sdiff hD
  have hOff : 0≤off := prod_nonneg (fun q h=>sub_nonneg.mpr ((hf q (mem_sdiff.mp h).1).2))
  have hRemoved : removed≤1 := prod_le_one₀ (fun q h=>sub_nonneg.mpr ((hf q (hD h)).2))
    (fun q h=>by linarith [(hf q (hD h)).1])
  have hLower : 1-(D.card:ℝ)*ρ≤removed := by
    have hSum : (∑ q∈D,f q)≤(D.card:ℝ)*ρ := by
      calc
        _ ≤ ∑ _q∈D,ρ := sum_le_sum hSmall
        _ = _ := by simp
    exact (sub_le_sub_left hSum _).trans (degree_gate_nohit_prod_lower D f (fun q h=>hf q (hD h)))
  refine ⟨hEq ▸ mul_le_of_le_one_right hOff hRemoved,?_⟩
  let b := (D.card:ℝ)*ρ
  change 1-b≤removed at hLower
  have hb : 0≤b := by
    by_cases h : D.Nonempty
    · obtain ⟨q,hq⟩ := h
      exact mul_nonneg (Nat.cast_nonneg _) ((hf q (hD hq)).1.trans (hSmall q hq))
    · simp [b,not_nonempty_iff_eq_empty.mp h]
  have hMul : 1≤(1+2*b)*removed := by
    have H := mul_le_mul_of_nonneg_left hLower (show 0≤1+2*b by linarith)
    have H2 := mul_nonneg hb (show 0≤1-2*b by dsimp [b]; linarith)
    nlinarith only [H,H2]
  calc
    off = off*1 := by ring
    _ ≤ off*((1+2*b)*removed) := mul_le_mul_of_nonneg_left hMul hOff
    _ = (1+2*(D.card:ℝ)*ρ)*full := by rw [←hEq]; dsimp [b]; ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

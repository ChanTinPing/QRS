module

public import Response.Zigzag.Gain
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P : Palm I Ω} {w : Finset I → ℝ}
  {A B : Finset I} {i : I}

def marginal (w : Finset I → ℝ) (A : Finset I) (i : I) :=
  (∑ T ∈ A.powerset, if i ∈ T then w T else 0) / partition w A

theorem absent (w : Finset I → ℝ) (hi : i ∉ A) : marginal w A i = 0 := by
  unfold marginal
  rw [sum_eq_zero,zero_div]
  intro T hT
  exact ite_eq_right (fun h => hi (mem_powerset.mp hT h))

theorem Packing.mass_nn (h : Packing P w) (A : Finset I) (i : I) : 0 ≤ marginal w A i := by
  apply div_nonneg _ (h.positive _).le
  apply sum_nonneg
  intro T _
  split
  · exact h.nn _
  exact le_rfl

theorem Packing.after {v : Finset I → ℝ} (h : Packing P w) (hv : Packing P v)
    (hw : ∀ T, w T ≤ v T) (ha : A ⊆ B) (hi : i ∉ A) :
    marginal v B i ≤ min 1 (value v B - value w A) := by
  have hz := hv.positive B
  have hp := h.positive A
  have he : (∑ T ∈ B.powerset, if i ∈ T then v T else 0) ≤
      partition v B - partition w A := by
    rw [le_sub_comm,as_sum,as_sum,← sum_sub_distrib]
    have hh : ∀ T ∈ A.powerset, w T = w T - (if i ∈ T then w T else 0) := by
      intro T hT
      rw [ite_eq_right (fun ht => hi (mem_powerset.mp hT ht)),sub_zero]
    rw [sum_congr rfl hh]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun T => v T - if i ∈ T then v T else 0) (powerset_mono.mpr ha) ?_)
    · apply sum_le_sum
      intro T _
      split
      · simp
      simpa using hw T
    intro T _ _
    split
    · simp
    simpa using hv.nn T
  apply (div_le_div_of_nonneg_right he hz.le).trans
  rw [sub_div,div_self hz.ne']
  apply le_min (sub_le_self _ (div_pos hp hz).le)
  have hh := log_le_sub_one_of_pos (div_pos hp hz)
  rw [log_div hp.ne' hz.ne'] at hh
  unfold value
  linarith

theorem marginal_sum (w : Finset I → ℝ) (A : Finset I) :
    (∑ i, marginal w A i) = (∑ T ∈ A.powerset, T.card * w T) / partition w A := by
  simp only [marginal,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp
end Response.Zigzag

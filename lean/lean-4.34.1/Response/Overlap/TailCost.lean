module

public import Response.Overlap.Row
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k u : ℝ}

theorem Row.debt_eq (h : Row k x) (hk : 2 < k) (j : I)
    (hu : mass x (univ.erase j) = u) :
    debt x j (u/(k-1)) = ∑ i ∈ univ.erase j, x i * log (x i) - u*log (u/(k-1)) := by
  have hp : 0 < k-1 := by linarith
  unfold mass at hu
  have hi (i : I) (he : i ∈ univ.erase j) :
      divCost (x i) (u/(k-1)) = x i * log (x i) - x i * log (u/(k-1)) - x i + u/(k-1) := by
    unfold divCost
    rcases (h.nn i).eq_or_lt with hz|hn
    · simp [← hz]
    have hpos : 0 < u := hn.trans_le (hu ▸ single_le_sum (f := x) (fun a _ => h.nn a) he)
    rw [log_div hn.ne' (by positivity),mul_sub]
  have hc : ((univ.erase j).card:ℝ) = k-1 := by
    rw [card_erase_of_mem (mem_univ j),Nat.cast_sub (card_pos.mpr ⟨j,mem_univ _⟩),
      card_univ,Nat.cast_one,h.card]
  unfold debt
  rw [sum_congr rfl hi,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hc,mul_div_cancel₀ _ hp.ne',← sum_mul,hu]
  ring

theorem Row.entropy_peak (h : Row k x) (hk : 2 < k) (j : I)
    (hu : mass x (univ.erase j) = u) :
    -(∑ i, x i * log (x i)) ≤ u*(1-log (u/(k-1))) - debt x j (u/(k-1)) := by
  rw [h.debt_eq hk j hu,← add_sum_erase _ _ (mem_univ j)]
  unfold mass at hu
  have he : x j + u = 1 := by rw [← hu,add_sum_erase _ _ (mem_univ _),h.total]
  have hh := test (h.nn j) zero_lt_one 0
  simp [divCost] at hh
  linarith
end Response.Overlap

module

public import Response.Regular.LocalFactor
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}

theorem low_criterion (c : Ω → B) {ν ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    {H J : B → B → ℝ} {μ : B → ℝ} (hard rare : B → Bool) {t τ u A : ℝ}
    (ht : 0 < t) (hb : t ≤ 1/2) (hτ : 0 < τ) (hu : 0 < u) (small : 4*τ ≤ u)
    (law : PortLaw ν ports H) (sym : ∀ a b, H a b = H b a)
    (planted : PortLaw ρ ports (productTable J μ))
    (js : ∀ a b, J a b = J b a)
    (jp : ∀ a b, 0 ≤ J a b) (cap : ∀ a b, J a b ≤ 2)
    (floor : ∀ a b, J a b = 0 ∨ 1/4 ≤ J a b)
    (he : ∀ a, rare a = true → out H a ≤ τ)
    (hm : ∀ a, u ≤ μ a)
    (hp : ∀ ω, 0 ≤ ν ω) (hq : ∀ ω, 0 < ρ ω)
    (ref : ∀ b, 0 < fiber c ρ b)
    (np : ∑ ω, ν ω = 1) (nq : ∑ ω, ρ ω = 1)
    (hd : 0 < (d:ℝ)) (ha : 0 ≤ A)
    (edge : (∑ a, cost (out H a) (μ a)) ≤
      544*(∑ b, cost (fiber c ν b) (fiber c ρ b)) + 15000000*gapEnergy H J)
    (mass : massForm J (out H) - 1 ≤ A*(∑ a, cost (out H a) (μ a)))
    (star : localEstimate c ports ν ρ H J hard rare t μ)
    (smallD : d*(A/2+rarePenalty u τ)*544 ≤ 1/4)
    (smallE : d*(A/2+rarePenalty u τ)*15000000 ≤ d*t/24)
    (feasible : (∑ x, cost (ν x) (ρ x)) ≤
      (d:ℝ)/2 * (∑ a, ∑ b, cost (H a b) (productTable J μ a b))) : ν = ρ := by
  have pos := table_pos law hd hp
  have n := table_unit law hd np
  have m := table_unit planted hd nq
  have mp (a) := hu.trans_le (hm a)
  have fl (a b) (h : 0 < H a b) : 1/4 ≤ J a b := by
    rcases floor a b with z | f
    · exact (h.ne' (table_support law planted hq hd
        (by unfold productTable; rw [z,zero_mul]))).elim
    · exact f
  have sp (a b) (h : 0 < H a b) : 0 < J a b :=
    lt_of_lt_of_le (by norm_num) (fl a b h)
  have sw (a b) : productTable J (out H) a b = productTable J (out H) b a := by
    unfold productTable; rw [js a b,mul_comm (out H a)]
  have log_edge :
      (∑ a, ∑ b, cost (H a b) (productTable J μ a b)) =
      ∑ a, ∑ b, H a b * log (H a b / productTable J μ a b) := by
    simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,n,m,sub_add_cancel]
  have fg : 0 ≤ (d:ℝ)/2 * (∑ a, ∑ b, H a b * log (H a b / productTable J μ a b)) -
      (∑ x, ν x * log (ν x / ρ x)) := by
    rw [cost_total _ _ np nq,log_edge] at feasible
    exact sub_nonneg.mpr feasible
  refine low_unique c (T:=wordTest H J hard rare t μ) (P:=edgeFactor J H μ)
    (G:=localFactor c ports ρ H J hard rare t μ) (Z:=stepNorm H J hard rare t)
    hard rare ht hb hτ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 4) hu small
    law sym pos (product_nn pos jp) sw n he (product_row_cap pos n cap) hm
    (step_norm_pos _ _ _ _ _) (step_scaled_sum pos sym jp sp ht.le hb hard rare)
    (product_domination pos sym jp fl) ?_ ?_ hp hq (test_nn pos jp ht.le hb hard rare mp)
    ?_ ref (fun a => (positive_ratio (ref a)).1) (fun a => (positive_ratio (ref a)).2)
    np nq hd ha ?_ edge mass star smallD smallE fg
  · intro a b h
    exact ⟨mul_pos (sp _ _ h) (mul_pos (mp _) (mp _)),test_pos pos sym sp ht.le hb hard rare mp h⟩
  · intro a b h
    exact ⟨mul_pos (sp _ _ h) (mul_pos (h.trans_le (out_bound pos _ _)) (mp _)),
      edge_factorization js a b,test_ratio pos sp hard rare t mp h⟩
  · intro ω h
    exact ⟨hq _,fun i => test_pos pos sym sp ht.le hb hard rare mp (used_entry law hp hd h i)⟩
  · intro a b
    change J a b * (out H a * out H b) * (μ a * μ b) =
      J a b * (μ a * μ b) * (out H a * out H b)
    ring

end Response.Regular

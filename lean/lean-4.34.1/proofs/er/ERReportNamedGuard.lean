module

public import ERBandWindow
@[expose] public section

/-! Paying an exceptional band after the actual named-hole nomination.
Even at the smallest allowed row, the denominator may be small; the
baseline's uniform superpolynomial tail pays the full inverse rate. -/
open scoped Classical Topology
open Filter Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ}

theorem late_named_guard_cost (hd : 0 < d) (l : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, 0 < n → n ≤ N d l i →
      exposure A l n (n*B l-hiddenPairs l i) (radius i) /
        (σ * ((hiddenPairs l i:ℝ) / (n*B l:ℕ))) < ε ∨ n*B l ≤ hiddenPairs l i := by
  have t := (loss_rapid A 1).const_mul (d/σ)
  rw [mul_zero] at t
  filter_upwards [exposure_uniform hd A l, t.eventually (gt_mem_nhds hε)] with i hh hi
  intro n hn htop
  by_cases hm : n*B l ≤ hiddenPairs l i
  · exact Or.inr hm
  left
  have hreq : 0 < n*B l-hiddenPairs l i := by omega
  have hHost : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have hVol : ((n*B l:ℕ):ℝ) ≤ d*host i := by
    have max := (div_le_iff₀ hHost).mp (sub_nonneg.mp (size_bounds hd l i).1)
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_right _ htop)).trans
      (by change (M d l i:ℝ) ≤ _; linarith only [max,Nat.cast_nonneg (α:=ℝ) (M d l i)])
  have hH : 1 ≤ (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  have hMc : 0 < ((n*B l:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hn (B_pos l)
  have hq := hh n _ htop (Nat.sub_le _ _) hn hreq
  have hL : 0 ≤ lossTail A i := by unfold lossTail; positivity
  refine (div_le_div_of_nonneg_right hq (by positivity)).trans_lt ?_
  have he : lossTail A i / (σ*((hiddenPairs l i:ℝ)/((n*B l:ℕ):ℝ))) =
      (lossTail A i * ((n*B l:ℕ):ℝ)) / (σ*(hiddenPairs l i:ℝ)) := by
    field_simp
  rw [he]
  have hv := mul_le_mul_of_nonneg_left hVol hL
  refine (div_le_div_of_nonneg_right hv (by positivity)).trans_lt ?_
  refine (div_le_div_of_nonneg_left (by positivity)
    hσ (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hσ.le)).trans_lt ?_
  simpa only [pow_one,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hi

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.late_named_guard_cost

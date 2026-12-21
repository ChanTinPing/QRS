module

public import ERRequestCount
@[expose] public section

/-! A failed shuffle forces a deficit in some tag. Impossible requests
are charged to their exact count and require no positivity hypothesis. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A] (rev : A → A)
    (μ : Probe.Law A) (h : ℕ)

def demandRate (s : A) := avg μ (needs rev s)

theorem rate_nonneg (s : A) : 0 ≤ demandRate rev μ s :=
  Probe.nonneg μ (fun _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)

def debit (s : A) (z : I d l i → Z l) (t : I d l i → Tape l A k)
    (a : Fin (M d l i - h) → A) : ℝ :=
  let c := demandRate rev μ s
  if c = 0 then (h:ℝ) * ∑ j, needs rev s (a j)
  else (|∑ j, (gives s (z j,t j) - (B l:ℝ)*c)| + |∑ j, (needs rev s (a j) - c)|) / c

theorem bad_charge (hr : Function.Involutive rev) (hm : h ≤ M d l i)
    (z : I d l i → Z l) (t : I d l i → Tape l A k) (a : Fin (M d l i - h) → A) :
    (h:ℝ) * (if feasible h rev (tapeTag t) (requestLaw h rev (tapeTag t) a)
      then 0 else (1:ℝ)) ≤ ∑ s, debit rev μ h s z t a := by
  have pos (s : A) (_ : s ∈ univ) : 0 ≤ debit rev μ h s z t a := by
    unfold debit
    dsimp only
    split
    · rw [← demand_sum]
      positivity
    exact div_nonneg (by positivity) (rate_nonneg rev μ s)
  split
  · rw [mul_zero]
    exact sum_nonneg pos
  next hf =>
    have hn : ¬Nonempty (Extensions h rev (tapeTag t) a) := fun he =>
      hf ⟨request_symm _ _ _ _,request_matched _ _ _ _ hr⟩
    rw [enough] at hn
    push Not at hn
    obtain ⟨s,hs⟩ := hn
    rw [mul_one]
    refine le_trans ?_ (single_le_sum pos (mem_univ s))
    unfold debit
    dsimp only
    split
    · rw [← demand_sum]
      exact le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ _ from Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hs)))
    next hn =>
      apply (le_div_iff₀ (lt_of_le_of_ne (rate_nonneg rev μ s) (Ne.symm hn))).mpr
      simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← stock_sum rev s z,← demand_sum,Nat.cast_sub hm]
      have hlt : ((Pairing.blank rev (tapeTag t)).stock s : ℝ) <
          (Pairing.demand rev (Pairing.asks rev a) s : ℝ) := by exact_mod_cast hs
      unfold M
      rw [Nat.cast_mul]
      refine le_trans ?_ (add_le_add (neg_le_abs _) (le_abs_self _))
      linarith! only [hlt]

end Response.ERLower.Macro

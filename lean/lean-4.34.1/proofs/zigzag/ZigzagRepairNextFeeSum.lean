module

public import ZigzagRepairNextFee
@[expose] public section

/-! Expectation of the total charge over all completions. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def pinCharge (h M : ℕ) (d p : ℝ) := (h:ℝ)*p^2 + 2*d*p + 1/M
def neutralCharge (h M : ℕ) (d p : ℝ) := (h:ℝ)*(h*p^4 + 2*d*p^3) + h*p^2/M
def finishError (b k s h N M : ℕ) (d : ℝ) :=
  let p := (b:ℝ)/N
  (s:ℝ)*pinCharge h M d p + k*neutralCharge h M d p

theorem fee_mean (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (hv : H ⊆ inside V) (hn : 0 < V.card-S.card) (hd : Degree H d) (dn : 0 ≤ d)
    (low : (pinned S τ D).card ≤ 2) (M : ℕ) :
    let p := (b:ℝ)/(↑(V.card-S.card):ℝ)
    (∑ σ ∈ optionsAt S τ, feeAt S τ H M D σ) ≤
      (V.card-S.card).factorial *
        ((if (pinned S τ D).Nonempty then pinCharge H.card M d p else 0) +
          neutralCharge H.card M d p) := by
  intro p
  have pp : 0 ≤ p := by unfold p; positivity
  have u := extra_count hs τ dv cap hv hn hd
  have count : (optionsAt S τ).card = (V.card-S.card).factorial := fixed_count hs τ
  by_cases h : (pinned S τ D).Nonempty
  · simp only [feeAt,ite_eq_left h,sum_add_distrib,sum_const,nsmul_eq_mul,count]
    have l : ((pinned S τ D).card:ℝ)*d*p ≤ 2*d*p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast low) dn) pp
    have near : 0 ≤ neutralCharge H.card M d p := by unfold neutralCharge; positivity
    refine (add_le_add_left u _).trans ?_
    rw [←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_add_of_le_of_nonneg (add_le_add_left (add_le_add_right l _) _) near
  have z := not_nonempty_iff_eq_empty.mp h
  have e (σ : Equiv.Perm V) (hσ : σ ∈ optionsAt S τ) :
      feeAt S τ H M D σ = crowded H D σ + ((holeColumn (H \ inside S) D σ).card:ℝ)/M := by
    rw [feeAt,ite_eq_right h,neutral_empty (mem_filter.mp hσ).2 z]
  rw [sum_congr rfl e,sum_add_distrib,←sum_div,ite_eq_right h,zero_add]
  simp only [z,card_empty,Nat.cast_zero,zero_mul,add_zero] at u
  refine (add_le_add (crowded_count hs τ dv cap hv hn hd z)
    (div_le_div_of_nonneg_right u (by positivity : (0:ℝ) ≤ M))).trans_eq ?_
  unfold neutralCharge p
  ring

theorem fee_total (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (hs : S ⊆ V)
    (τ : Equiv.Perm V) (sparse : ∀ D ∈ P, (pinned S τ D).card ≤ 2)
    (hd : Degree H d) (dn : 0 ≤ d) (hn : 0 < V.card-S.card) (M : ℕ) :
    (∑ σ ∈ optionsAt S τ, ∑ D : P, feeAt S τ H M D.val σ) ≤
      (V.card-S.card).factorial * finishError b k S.card H.card (V.card-S.card) M d := by
  let p := (b:ℝ)/(↑(V.card-S.card):ℝ)
  have f (i : P) :=
    fee_mean hs τ (mem_powerset.mp (mem_filter.mp
      (mem_powerset.mp (mem_filter.mp hp).1 i.property)).1)
      (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 i.property)).2).2.le
      hv hn hd dn (sparse _ i.property) M
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => f i)).trans ?_
  rw [←mul_sum,sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,Fintype.card_coe,(mem_filter.mp hp).2.1]
  have pos : 0 ≤ pinCharge H.card M d p := by unfold pinCharge p; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pin_few hp S τ)) pos) _) (by positivity)

#print axioms fee_total
end Response.Zigzag.Replica.FibreRepair.Transition
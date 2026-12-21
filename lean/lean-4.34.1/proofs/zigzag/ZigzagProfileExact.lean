module

public import ZigzagProfileBill
public import ZigzagProfileMass
@[expose] public section

/-! Exact reconciliation of the integer profile and the permutation
normalization used in the large-overlap calculation. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair.Witness
variable {n c k : ℕ} {V : Block n} {P : Finset (Block n)} {f : ℕ → ℕ}

theorem class_range (hp : P ∈ parts V (c+1) k) :
    ∀ A ∈ P, A.card ∈ Ico 1 (c+1) :=
  fun _ h => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 h)).2

theorem exact_points (hp : P ∈ parts V (c+1) k) : points P = V.card := by
  obtain ⟨_,_,hv,hd⟩ := mem_filter.mp hp
  rw [points_eq (fun D hD U hU => hd D hD U hU),hv]

theorem exact_mass (hp : P ∈ parts V (c+1) k)
    (hm : ∀ i ∈ Ico 1 (c+1), multiplicity P i = f i) :
    log (expectedPartitions c P) = logMass (c+1) V.card f := by
  have ha : log (blockFactor P) = ∑ i ∈ Ico 1 (c+1), (f i:ℝ) * log (d i) := by
    rw [blockFactor,log_prod (fun A _ => (d_pos A.card).ne')]
    exact (histogram_sum (class_range hp) hm (fun i => log (d i))).trans
      (sum_congr rfl (fun _ _ => mul_comm _ _))
  have hz : classes P 0 = ∅ := by
    rw [classes,filter_eq_empty_iff]
    intro A hA
    exact (show 0 < A.card from (mem_Ico.mp (class_range hp A hA)).1).ne'
  have hs : log (sizeFactor c P) = ∑ i ∈ Ico 1 (c+1), log ((f i).factorial:ℝ) := by
    rw [sizeFactor,log_prod (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Fin.sum_univ_eq_sum_range (f:=fun i => log ((classes P i).card.factorial:ℝ)),
      ← sum_range_add_sum_Ico _ (show 1 ≤ c+1 by omega)]
    simp only [sum_range_one,hz,card_empty,Nat.factorial_zero,Nat.cast_one,log_one,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [← hm i hi]
    rfl
  rw [log_expected,exact_points hp,ha,hs,logMass,sum_add_distrib,Lfac]
  ring

#print axioms exact_mass
end Response.Zigzag.Replica.Profile

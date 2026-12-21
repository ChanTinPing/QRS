module

public import ERFactoryShortfall
public import Response.ER.Compact
@[expose] public section

/-! The positive degree classes alone leave asymptotic room for the
packing. A block with a large local alphabet only pays for occupied names. -/
noncomputable section
namespace Response.ERLower
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

variable {I X V : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V]
variable {n m b : ℕ}

theorem factory_active_le (w : PairWord V b) (A : ℕ) :
    (factoryActive w : ℝ) ≤
      (∑ a ∈ Icc 1 A, (histogram (pairDegree w) a:ℝ)) + (2*b:ℝ)/(A+1:ℝ) := by
  have total : (∑ v, (pairDegree w v : ℝ)) = 2*b := by
    rw [← Nat.cast_sum]
    simp only [pairDegree, Profile.total, Slots, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  rw [← total, sum_div]
  simp only [factoryActive, Fintype.card_subtype, ← sum_boole, hist_sum, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases pos : 0 < pairDegree w v
  · rw [ite_eq_left pos]
    by_cases small : pairDegree w v ≤ A
    · rw [sum_ite_eq,ite_eq_left (mem_Icc.mpr ⟨pos,small⟩)]
      exact le_add_of_nonneg_right (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [one_le_div (by positivity : 0 < (A:ℝ)+1)]
      exact_mod_cast Nat.lt_of_not_ge small
  · rw [ite_eq_right pos]
    positivity

omit [DecidableEq I] in
theorem factory_active_mean (q : I → Probe.Law X) (blocks : I → X → PairWord V b)
    (slots : I × Slots b ≃ Slots m) (A : ℕ) (n : ℕ) :
    (∑ i, avg (q i) (fun x => (factoryActive (blocks i x):ℝ))) / n ≤
      (∑ a ∈ Icc 1 A, factoryMean q blocks n a) + (2*m/n:ℝ) / (A+1:ℝ) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    Probe.mono (q i) (fun x => factory_active_le (blocks i x) A))
  simp only [Probe.add, avg_const, avg_finset_sum', sum_add_distrib, sum_const,
    card_univ,nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq
  rw [add_div, sum_comm, sum_div]
  have count := Fintype.card_congr slots
  simp only [Slots, Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at count
  have c : (Fintype.card I:ℝ) * (b*2:ℝ) = m*2 := by exact_mod_cast count
  unfold factoryMean factoryDegree
  congr 1
  rw [← mul_div_assoc, mul_comm (2:ℝ) (b:ℝ), c]
  ring

#print axioms factory_active_mean
end Response.ERLower

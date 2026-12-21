module

public import ZigzagRepairNextJoint
@[expose] public section

/-! The second factorial moment in an unoccupied column. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def crowded (H : ER.Edges n) (D : Block n) (σ : Equiv.Perm V) : ℝ :=
  if (holeColumn H D σ).card ≤ 1 then 0 else 1

theorem crowded_bound (H : ER.Edges n) (D : Block n) (σ : Equiv.Perm V) :
    crowded H D σ ≤ ∑ e ∈ H, ∑ f ∈ H.erase e, if jointHit D e f σ then (1:ℝ) else 0 := by
  unfold crowded
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  rename_i bad
  rw [card_le_one] at bad
  push Not at bad
  obtain ⟨e,he,f,hf,ne⟩ := bad
  let r (e : Pair n) := ∑ f ∈ H.erase e, if jointHit D e f σ then (1:ℝ) else 0
  refine le_trans ?_ (single_le_sum (f:=r) (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
    (mem_inter.mp he).2)
  refine le_trans ?_ (single_le_sum (f:=fun x => if jointHit D e x σ then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_erase.mpr ⟨ne.symm,(mem_inter.mp hf).2⟩))
  rw [ite_eq_left (show jointHit D e f σ from ⟨(mem_inter.mp he).1,(mem_inter.mp hf).1⟩)]

theorem joint_price_sum (hd : Degree H d) (hv : H ⊆ inside V) (he : e ∈ H)
    {p : ℝ} (pn : 0 ≤ p) :
    (∑ f ∈ H.erase e, jointPrice e f p) ≤ H.card*p^4 + 2*d*p^3 := by
  have a := total_touched (hd.mono (erase_subset e H)) (ends e)
  rw [end_size (inside_subset _ (hv he)),Nat.cast_ofNat] at a
  unfold jointPrice
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset e H)))
    (by positivity)) (mul_le_mul_of_nonneg_right a (by positivity))

theorem crowded_count (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (hv : H ⊆ inside V) (hn : 0 < V.card-S.card) (hd : Degree H d) (z : pinned S τ D = ∅) :
    let p := (b:ℝ)/(↑(V.card-S.card):ℝ)
    (∑ σ ∈ optionsAt S τ, crowded H D σ) ≤
      (V.card-S.card).factorial * (H.card * (H.card*p^4 + 2*d*p^3)) := by
  intro p
  refine (sum_le_sum fun σ _ => crowded_bound H D σ).trans ?_
  rw [sum_comm,←nsmul_eq_mul H.card,←sum_const,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm]
  simp_rw [sum_boole]
  refine (sum_le_sum (fun f hf => joint_column hs τ dv cap (hv hx)
    (hv (mem_erase.mp hf).2) (mem_erase.mp hf).1 hn z)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (joint_price_sum hd hv hx (by positivity)) (by positivity)

#print axioms crowded_count
end Response.Zigzag.Replica.FibreRepair.Transition